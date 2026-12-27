/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Corepresentable
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Category.CommAlgCat.Corepresentable
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
import TauCeti.LinearAlgebra.LinearIndependent.Semilinear

/-!
# Representability of the twisted centralizer over an infinite extension

Let `L / K` be an extension of fields, possibly of infinite degree, and let `σ` be an endomorphism
of `L` over `K` whose fixed elements all lie in `K`. For instance `K` is a nonarchimedean local
field, `L` is the completion of its maximal unramified extension and `σ` is the Frobenius. Let
`G = Spec H` be an affine group over `K` and let `b ∈ G(L)` be any point. We show that the functor

`J_b : A ↦ {g ∈ G(A ⊗[K] L) | g b = b σ(g)}`

of commutative `K`-algebras (`AlgHom.twistedCentralizerFunctor σ b`) is represented by an affine
group over `K`. It is of finite type if `G` is, and its base change to `L` is a closed subgroup
of `G_L`.

If `L / K` is infinite, the functor `A ↦ G(A ⊗[K] L)` is in general not representable, so `J_b` is
not obtained as a closed subgroup of a Weil restriction. The point is that the equation
`g b = b σ(g)` bounds `g`. Let `C` be a finite-dimensional subcoalgebra of `H`. The linear maps
`v : C → L` with `v * b = b * σ(v)` for the convolution product form a `K`-subspace of
`Hom_K(C, L)`. As in Galois descent, elements of this subspace that are linearly independent over
`K` are linearly independent over `L`, so the subspace has a finite basis `d₁, …, dₙ` over `K`. The
restriction to `C` of a point `g ∈ J_b(A)` is then `∑ aⱼ ⊗ dⱼ` for some `aⱼ ∈ A`
(`AlgHom.exists_linearIndependent_forall_exists_sum_tmul`). So `g` is determined by finitely many
coordinates for each element of `H`, and representability follows from
`CategoryTheory.Functor.isCorepresentable_of_forall_mem_range_lTensor`. The independence over `L`
also shows that the coordinates `1 ⊗ aⱼ` are `L`-linear combinations of values of `g`, and this
gives the closed embedding into `G_L`.

If `L` is finite over `K`, the twisted centralizer is also the closed subgroup
`TauCeti.CommHopfAlgCat.sigmaCentralizer` of the Weil restriction of `G_L`
(`TauCeti.CommHopfAlgCat.twistedCentralizerIsoSigmaCentralizer`).

## Main definitions

* `TauCeti.CommHopfAlgCat.twistedCentralizer`: the affine group `J_b` over `K`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerPointsIso`: it represents the functor `J_b`; on the
  points over one algebra this is `TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerPoint`: the universal point, with values in
  `K[J_b] ⊗[K] L`.
* `TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer`: the homomorphism `(J_b)_L → G_L`, as a
  map of coordinate rings.

## Main results

* `AlgHom.isCorepresentable_twistedCentralizerFunctor`: the functor `J_b` is corepresentable.
* `TauCeti.CommHopfAlgCat.finiteType_twistedCentralizer`: `J_b` is of finite type if `G` is.
* `TauCeti.CommHopfAlgCat.toBaseChangeTwistedCentralizer_surjective`: `(J_b)_L → G_L` is a closed
  embedding.
* `TauCeti.CommHopfAlgCat.twistedCentralizerIsoOfPoints`: every affine group with the points of
  `J_b` is isomorphic to `J_b`.
* `AlgHom.injective_mapValue_productMap_twistedCentralizerBaseChange`: for an `L`-algebra `A`, the
  map `J_b(A) → G(A)` induced by `A ⊗[K] L → A` is injective.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), Proposition 1.12, for decent points.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

namespace AlgHom

section Coalgebra

variable {K L C : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup C] [Module K C]
  [Coalgebra K C] (σ : L →ₐ[K] L)

/-- For a linear map `b : C → L` on a coalgebra, the `K`-linear endomorphism
`v ↦ v * b - b * σ(v)` of the convolution algebra of linear maps `C → L`. -/
private noncomputable def convTwistedCommutator (b : WithConv (C →ₗ[K] L)) :
    WithConv (C →ₗ[K] L) →ₗ[K] WithConv (C →ₗ[K] L) :=
  LinearMap.mulRight K b - LinearMap.mulLeft K b ∘ₗ σ.convPostcomp.toLinearMap

private theorem convTwistedCommutator_apply (b v : WithConv (C →ₗ[K] L)) :
    convTwistedCommutator σ b v = v * b - b * σ.convPostcomp v := (rfl)

variable {σ}

/-- **Descent.** Linear maps `v` with `v * b = b * σ(v)` that are linearly independent over `K` are
linearly independent over `L`, if `b` is invertible for the convolution product. -/
private theorem linearIndependent_coe_ker_convTwistedCommutator
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (C →ₗ[K] L)}
    (hb : IsUnit b) {ι : Type*} {v : ι → LinearMap.ker (convTwistedCommutator σ b)}
    (hv : LinearIndependent K v) : LinearIndependent L fun i ↦ (v i : WithConv (C →ₗ[K] L)) := by
  let P : WithConv (C →ₗ[K] L) →ₛₗ[(σ : L →+* L)] WithConv (C →ₗ[K] L) :=
    { toFun v := b * σ.convPostcomp v
      map_add' v w := by rw [map_add, mul_add]
      map_smul' l v := by
        have : σ.convPostcomp (l • v) = σ l • σ.convPostcomp v := by ext; simp
        rw [this, mul_smul_comm]; rfl }
  have : IsScalarTower K L (WithConv (C →ₗ[K] L)) :=
    ⟨fun a l v ↦ WithConv.ext (smul_assoc a l v.ofConv)⟩
  exact (hv.map' _ (Submodule.ker_subtype _)).extend_scalars_of_semilinear_eq
    (fun x hx ↦ (hσ x hx).imp fun a ha ↦ by simpa [Algebra.smul_def] using ha) P
    (LinearMap.mulRight L b) hb.mul_left_injective fun i ↦ (sub_eq_zero.1 (v i).property).symm

/-- If `C` is finite-dimensional, then so is the space of the linear maps `v` with
`v * b = b * σ(v)`. -/
private theorem finite_ker_convTwistedCommutator [Module.Finite K C]
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
    {b : WithConv (C →ₗ[K] L)} (hb : IsUnit b) :
    Module.Finite K (LinearMap.ker (convTwistedCommutator σ b)) := by
  have : Module.Finite L (WithConv (C →ₗ[K] L)) :=
    .equiv (WithConv.linearEquiv L (C →ₗ[K] L)).symm
  let B := Module.Basis.ofVectorSpace K (LinearMap.ker (convTwistedCommutator σ b))
  have := (linearIndependent_coe_ker_convTwistedCommutator hσ hb B.linearIndependent).finite
  exact .of_basis B

omit [Coalgebra K C] in
/-- Evaluation at `c`, as a linear map. -/
private noncomputable def convEval (c : C) : WithConv (C →ₗ[K] L) →ₗ[K] L :=
  LinearMap.applyₗ c ∘ₗ (WithConv.linearEquiv K (C →ₗ[K] L)).toLinearMap

/-- Taking linear maps `v` with `v * b = b * σ(v)` commutes with the flat base change from `K` to
`A`: a solution `g` with values in `A ⊗[K] L` comes from a tensor in `A ⊗[K] ker`. -/
private theorem exists_forall_eq_lTensor_convEval [Module.Finite K C] {A : Type*} [CommRing A]
    [Algebra K A] {b : WithConv (C →ₗ[K] L)} {g : WithConv (C →ₗ[K] A ⊗[K] L)}
    (hg : g * Algebra.TensorProduct.includeRight.convPostcomp b =
      Algebra.TensorProduct.includeRight.convPostcomp b *
        (Algebra.TensorProduct.map (.id K A) σ).convPostcomp g) :
    ∃ t : A ⊗[K] LinearMap.ker (convTwistedCommutator σ b), ∀ c,
      g c = (convEval c ∘ₗ (LinearMap.ker (convTwistedCommutator σ b)).subtype).lTensor A t := by
  let Φ : A ⊗[K] WithConv (C →ₗ[K] L) ≃ₗ[K] WithConv (C →ₗ[K] A ⊗[K] L) :=
    (WithConv.linearEquiv K (C →ₗ[K] L)).lTensor A ≪≫ₗ
      lTensorHomEquivHomLTensor K C A L ≪≫ₗ (WithConv.linearEquiv K _).symm
  have hΦ (a : A) (v : WithConv (C →ₗ[K] L)) (c : C) : Φ (a ⊗ₜ v) c = a ⊗ₜ[K] v c := by
    simp [Φ]
  have hΦ' (t : A ⊗[K] WithConv (C →ₗ[K] L)) (c : C) : Φ t c = (convEval c).lTensor A t := by
    induction t with
    | tmul a v => simp [hΦ, convEval]
    | add s t hs ht => simp [← hs, ← ht]
  have hδ (t : A ⊗[K] WithConv (C →ₗ[K] L)) : Φ ((convTwistedCommutator σ b).lTensor A t) =
      Φ t * Algebra.TensorProduct.includeRight.convPostcomp b -
      Algebra.TensorProduct.includeRight.convPostcomp b *
        (Algebra.TensorProduct.map (AlgHom.id K A) σ).convPostcomp (Φ t) := by
    induction t with
    | tmul a v =>
      ext c
      let 𝓡 := Coalgebra.Repr.arbitrary K c
      simp [hΦ, convTwistedCommutator_apply, 𝓡.convMul_apply, TensorProduct.tmul_sub,
        TensorProduct.tmul_sum]
    | add s t hs ht =>
      simp only [map_add, hs, ht, add_mul, mul_add]
      abel
  obtain ⟨t, rfl⟩ := Φ.surjective g
  have ht : t ∈ LinearMap.ker ((convTwistedCommutator σ b).lTensor A) := by
    rw [LinearMap.mem_ker, ← Φ.map_eq_zero_iff, hδ, hg, sub_self]
  rw [LinearMap.exact_iff.1 (Module.Flat.lTensor_exact A
    (LinearMap.exact_subtype_ker_map (convTwistedCommutator σ b)))] at ht
  obtain ⟨s, rfl⟩ := ht
  exact ⟨s, fun c ↦ by rw [hΦ', LinearMap.lTensor_comp, LinearMap.comp_apply]⟩

/-- The form of the solutions of `g * b = b * σ(g)` with values in `A ⊗[K] L`, on a
finite-dimensional coalgebra. -/
private theorem exists_linearIndependent_forall_exists_sum_tmul_of_isUnit [Module.Finite K C]
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (C →ₗ[K] L)}
    (hb : IsUnit b) :
    ∃ (n : ℕ) (d : Fin n → C → L), LinearIndependent L d ∧
      ∀ (A : Type w) [CommRing A] [Algebra K A] (g : WithConv (C →ₗ[K] A ⊗[K] L)),
        g * Algebra.TensorProduct.includeRight.convPostcomp b =
          Algebra.TensorProduct.includeRight.convPostcomp b *
            (Algebra.TensorProduct.map (.id K A) σ).convPostcomp g →
        ∃ a : Fin n → A, ∀ c, g c = ∑ j, a j ⊗ₜ[K] d j c := by
  have := finite_ker_convTwistedCommutator hσ hb
  let B := Module.finBasis K (LinearMap.ker (convTwistedCommutator σ b))
  let toFun : WithConv (C →ₗ[K] L) →ₗ[L] C → L :=
    { toFun v := v, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine ⟨_, fun j c ↦ (B j).val c, ?_, fun A _ _ g hg ↦ ?_⟩
  · exact (linearIndependent_coe_ker_convTwistedCommutator hσ hb B.linearIndependent).map'
      toFun (LinearMap.ker_eq_bot.2 fun v w h ↦ WithConv.ext (DFunLike.coe_injective h))
  obtain ⟨t, ht⟩ := exists_forall_eq_lTensor_convEval hg
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_right B t
  exact ⟨a, fun c ↦ by simp [ht, Finsupp.sum_fintype, convEval]⟩

end Coalgebra

section Points

variable {K : Type u} {H : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [Ring H]
  [HopfAlgebra K H] {σ : L →ₐ[K] L}

/-- The equation `g * b = b * σ(g)` that defines the twisted centralizer, in the convolution algebra
of linear maps. -/
private theorem mem_twistedCentralizerBaseChange_iff_toLinearMap {A : Type*} [CommRing A]
    [Algebra K A] {b : WithConv (H →ₐ[K] L)} {g : WithConv (H →ₐ[K] A ⊗[K] L)} :
    g ∈ twistedCentralizerBaseChange σ A b ↔
      toConv g.ofConv.toLinearMap *
          Algebra.TensorProduct.includeRight.convPostcomp (toConv b.ofConv.toLinearMap) =
        Algebra.TensorProduct.includeRight.convPostcomp (toConv b.ofConv.toLinearMap) *
          (Algebra.TensorProduct.map (.id K A) σ).convPostcomp (toConv g.ofConv.toLinearMap) := by
  rw [mem_twistedCentralizerBaseChange_iff, mapValue_apply, mapValue_apply, WithConv.ext_iff,
    ← AlgHom.toLinearMap_injective.eq_iff, ← toConv_injective.eq_iff,
    toLinearMap_convMul, toLinearMap_convMul]
  rfl

/-- **The points of the twisted centralizer are bounded.** Suppose that the elements of `L` fixed by
`σ` lie in `K`, and let `b ∈ G(L)`. Every `h : H` lies in a subspace `C` of `H` with finitely many
functions `d₁, …, dₙ : C → L`, linearly independent over `L`, such that for every `K`-algebra `A`
the restriction to `C` of a point `g ∈ J_b(A)` is `∑ aⱼ ⊗ dⱼ` for some `aⱼ ∈ A`. -/
theorem exists_linearIndependent_forall_exists_sum_tmul
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L)) (h : H) :
    ∃ (C : Submodule K H) (n : ℕ) (d : Fin n → C → L), h ∈ C ∧ LinearIndependent L d ∧
      ∀ (A : Type w) [CommRing A] [Algebra K A], ∀ g ∈ twistedCentralizerBaseChange σ A b,
        ∃ a : Fin n → A, ∀ c : C, g.ofConv c = ∑ j, a j ⊗ₜ[K] d j c := by
  obtain ⟨D, hD, hh⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) h
  let := D.coalgebra
  let ι := D.subtypeCoalgHom
  have hb : IsUnit (toConv b.ofConv.toLinearMap) := isUnit_iff_exists.2
    ⟨_, algHom_toConv_mul_toConv_inv b, algHom_toConv_inv_mul_toConv b⟩
  obtain ⟨n, d, hd, hgd⟩ :=
    exists_linearIndependent_forall_exists_sum_tmul_of_isUnit.{w} hσ (hb.map ι.convPrecomp)
  refine ⟨D.toSubmodule, n, d, hh, hd, fun A _ _ g hg ↦ ?_⟩
  have hg := congrArg ι.convPrecomp (mem_twistedCentralizerBaseChange_iff_toLinearMap.1 hg)
  rw [map_mul, map_mul] at hg
  obtain ⟨a, ha⟩ := hgd A _ hg
  exact ⟨a, fun c ↦ (congrArg g.ofConv (D.subtypeCoalgHom_apply c)).symm.trans (ha c)⟩

/-- Suppose that the elements of `L` fixed by `σ` lie in `K`. For an `L`-algebra `A`, a point
`g ∈ G(A ⊗[K] L)` with `g b = b σ(g)` is determined by its image in `G(A)` under the map
`A ⊗[K] L → A`, `a ⊗ l ↦ l a`. -/
theorem injective_mapValue_productMap_twistedCentralizerBaseChange
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L)) (A : Type w)
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] :
    Function.Injective fun g : twistedCentralizerBaseChange σ A b ↦
      mapValue (Algebra.TensorProduct.productMap (.id K A) (IsScalarTower.toAlgHom K L A))
        (g : WithConv (H →ₐ[K] A ⊗[K] L)) := by
  intro g g' hgg'
  refine Subtype.ext (WithConv.ext (AlgHom.ext fun h ↦ ?_))
  obtain ⟨C, n, d, hh, hd, hC⟩ := exists_linearIndependent_forall_exists_sum_tmul.{u, v, w} hσ b h
  obtain ⟨a, ha⟩ := hC A g.val g.property
  obtain ⟨a', ha'⟩ := hC A g'.val g'.property
  -- The relation `∑ dⱼ(c) • (aⱼ - a'ⱼ) = 0` for all `c` forces `a = a'`.
  have hT : Fintype.linearCombination L (fun j ↦ a j - a' j) = 0 := by
    refine LinearMap.ext_on_range (span_flip_eq_top_iff_linearIndependent.2 hd) fun c ↦ ?_
    have := congr(($hgg').ofConv c)
    simp only [mapValue_apply, ofConv_toConv, AlgHom.comp_apply, ha, ha'] at this
    simpa [Fintype.linearCombination_apply, flip, Algebra.smul_def, mul_comm, sub_mul,
      sub_eq_zero] using this
  have haa' (j : Fin n) : a j = a' j :=
    sub_eq_zero.1 (by simpa using LinearMap.congr_fun hT (Pi.single j 1))
  exact (ha ⟨h, hh⟩).trans (by simp only [haa', ha' ⟨h, hh⟩])

/-- The difference of the two sides of `f * b = b * σ(f)` at `h`, for an arbitrary function `f`. -/
private noncomputable def twistedDefect (σ : L →ₐ[K] L) (b : WithConv (H →ₐ[K] L)) {A : Type*}
    [CommRing A] [Algebra K A] (f : H → A ⊗[K] L) (h : H) : A ⊗[K] L :=
  ∑ i ∈ (Coalgebra.Repr.arbitrary K h).index,
    (f ((Coalgebra.Repr.arbitrary K h).left i) *
        1 ⊗ₜ[K] b.ofConv ((Coalgebra.Repr.arbitrary K h).right i) -
      1 ⊗ₜ[K] b.ofConv ((Coalgebra.Repr.arbitrary K h).left i) *
        Algebra.TensorProduct.map (.id K A) σ (f ((Coalgebra.Repr.arbitrary K h).right i)))

/-- The difference `f * b - b * σ(f)` is natural in the value algebra. -/
private theorem map_twistedDefect (b : WithConv (H →ₐ[K] L)) {A B : Type*} [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (f : H → A ⊗[K] L) (h : H) :
    Algebra.TensorProduct.map φ (.id K L) (twistedDefect σ b f h) =
      twistedDefect σ b (fun x ↦ Algebra.TensorProduct.map φ (.id K L) (f x)) h := by
  have hcomm : (Algebra.TensorProduct.map φ (.id K L)).comp
      (Algebra.TensorProduct.map (.id K A) σ) =
        (Algebra.TensorProduct.map (.id K B) σ).comp (Algebra.TensorProduct.map φ (.id K L)) :=
    Algebra.TensorProduct.map_comp_map_of_comp_eq_left σ rfl
  have hcomm (t : A ⊗[K] L) := AlgHom.congr_fun hcomm t
  simp only [AlgHom.comp_apply] at hcomm
  simp [twistedDefect, hcomm]

/-- A point `g` lies in the twisted centralizer when the difference `g * b - b * σ(g)` vanishes. -/
private theorem mem_twistedCentralizerBaseChange_iff_twistedDefect {b : WithConv (H →ₐ[K] L)}
    {A : Type*} [CommRing A] [Algebra K A] {g : WithConv (H →ₐ[K] A ⊗[K] L)} :
    g ∈ twistedCentralizerBaseChange σ A b ↔ ∀ h, twistedDefect σ b g.ofConv h = 0 := by
  rw [mem_twistedCentralizerBaseChange_iff_toLinearMap, WithConv.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun h ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary K h
  rw [twistedDefect, Finset.sum_sub_distrib, sub_eq_zero, 𝓡.convMul_apply, 𝓡.convMul_apply]
  rfl

/-- **The twisted centralizer is representable.** Let `L / K` be an extension of fields and let `σ`
be an endomorphism of `L` over `K` whose fixed elements lie in `K`. For every affine group
`G = Spec H` over `K` and every `b ∈ G(L)`, the functor `A ↦ {g ∈ G(A ⊗[K] L) | g b = b σ(g)}` is
corepresentable.

The hypothesis on `σ` cannot be dropped: for `σ = id`, `b = 1` and the additive group the functor is
`A ↦ A ⊗[K] L`, which does not commute with infinite products if `L / K` is infinite. -/
theorem isCorepresentable_twistedCentralizerFunctor
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L)) :
    (twistedCentralizerFunctor.{u, u, u, v} σ b ⋙ forget GrpCat).IsCorepresentable := by
  refine Functor.isCorepresentable_of_forall_mem_range_lTensor (V := L) (X := H)
    (twistedCentralizerFunctor.{u, u, u, v} σ b ⋙ forget GrpCat)
    (fun A (g : twistedCentralizerBaseChange σ A b) h ↦ g.val.ofConv h)
    (fun A g g' hgg' ↦ ?_) (fun A B φ g h ↦ ?_) (fun h ↦ ?_) fun A f ↦ ?_
  · exact Subtype.ext (WithConv.ext (AlgHom.ext (congrFun hgg')))
  · have := congr(($(coe_twistedCentralizerBaseChangeMap_apply σ b φ.hom g)).ofConv h)
    rw [mapValue_apply] at this
    exact this
  · obtain ⟨C, n, d, hh, -, hd⟩ := exists_linearIndependent_forall_exists_sum_tmul.{u} hσ b h
    refine ⟨.span K (Set.range fun j ↦ d j ⟨h, hh⟩), Submodule.fg_span (Set.finite_range _),
      fun A g ↦ ?_⟩
    obtain ⟨a, ha⟩ := hd A g.val g.property
    exact ⟨∑ j, a j ⊗ₜ ⟨d j ⟨h, hh⟩, Submodule.subset_span ⟨j, rfl⟩⟩, by simp [ha ⟨h, hh⟩]⟩
  · refine ⟨Set.range (fun p : H × H ↦ f (p.1 + p.2) - (f p.1 + f p.2)) ∪
      Set.range (fun p : H × H ↦ f (p.1 * p.2) - f p.1 * f p.2) ∪
      Set.range (fun r : K ↦ f (algebraMap K H r) - algebraMap K _ r) ∪
      Set.range (twistedDefect σ b f), fun B φ ↦ ?_⟩
    let ψ := Algebra.TensorProduct.map φ.hom (.id K L)
    have hψ : φ.hom.toLinearMap.rTensor L = ψ.toLinearMap := by ext; simp [ψ]
    simp only [hψ, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall,
      AlgHom.toLinearMap_apply, map_sub, sub_eq_zero, map_add, map_mul, AlgHom.commutes, ψ,
      map_twistedDefect]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨⟨⟨hadd, hmul⟩, hK⟩, hb⟩ ↦ ?_⟩
    · simp only [← hg, map_add, map_mul, AlgHom.commutes, implies_true, true_and]
      exact mem_twistedCentralizerBaseChange_iff_twistedDefect.1 g.property
    · let g : H →ₐ[K] B ⊗[K] L :=
        { toFun x := Algebra.TensorProduct.map φ.hom (.id K L) (f x)
          map_one' := by simpa [Algebra.TensorProduct.one_def] using hK 1
          map_mul' := hmul
          map_zero' := by simpa using hK 0
          map_add' := hadd
          commutes' := hK }
      exact ⟨⟨toConv g, mem_twistedCentralizerBaseChange_iff_twistedDefect.2 hb⟩, fun _ ↦ rfl⟩

end Points

end AlgHom

namespace TauCeti.CommHopfAlgCat

section Representability

variable {K H L : Type u} [Field K] [Ring H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))

/-- **The algebraic `σ`-centralizer of an arbitrary point.** Let `L / K` be an extension of fields
and `σ` an endomorphism of `L` over `K` whose fixed elements lie in `K`. For an affine group
`G = Spec H` over `K` and `b ∈ G(L)`, this is the affine group over `K` whose points over `A` are
the `g ∈ G(A ⊗[K] L)` with `g b = b σ(g)` (`twistedCentralizerPointsMulEquiv`). -/
noncomputable def twistedCentralizer : _root_.CommHopfAlgCat.{u} K :=
  haveI := AlgHom.isCorepresentable_twistedCentralizerFunctor hσ b
  (AlgHom.twistedCentralizerFunctor σ b).commHopfAlgCatOfCorepresentableBy
    (Functor.corepresentableBy _)

/-- The functor of points of `twistedCentralizer hσ b` is the twisted centralizer functor. -/
noncomputable def twistedCentralizerPointsIso :
    HopfAlgebra.pointsFunctor (R := K) (H := twistedCentralizer hσ b) ≅
      AlgHom.twistedCentralizerFunctor.{u, u, u, u} σ b :=
  Functor.commHopfAlgCatOfCorepresentableByPointsIso _ _

/-- The points of `twistedCentralizer hσ b` over `A` are the `g ∈ G(A ⊗[K] L)` with
`g b = b σ(g)`. -/
noncomputable def twistedCentralizerPointsMulEquiv (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (twistedCentralizer hσ b →ₐ[K] A) ≃* AlgHom.twistedCentralizerBaseChange σ A b :=
  ((twistedCentralizerPointsIso hσ b).app (CommAlgCat.of K A)).groupIsoToMulEquiv

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- The identification `twistedCentralizerPointsMulEquiv` is natural in the `K`-algebra `A`. -/
theorem mapValue_twistedCentralizerPointsMulEquiv (φ : A →ₐ[K] B)
    (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
        (twistedCentralizerPointsMulEquiv hσ b A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      twistedCentralizerPointsMulEquiv hσ b B (AlgHom.mapValue φ x) := by
  rw [← AlgHom.coe_twistedCentralizerBaseChangeMap_apply]
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    ((twistedCentralizerPointsIso hσ b).hom.naturality (CommAlgCat.ofHom φ)) x).symm

/-- The universal point `u` of the twisted centralizer: a point of `G` with values in
`K[J_b] ⊗[K] L` and with `u b = b σ(u)`. -/
noncomputable def twistedCentralizerPoint :
    WithConv (H →ₐ[K] twistedCentralizer hσ b ⊗[K] L) :=
  twistedCentralizerPointsMulEquiv hσ b _ (toConv (.id K _))

/-- The universal point satisfies `u b = b σ(u)`. -/
theorem twistedCentralizerPoint_mem : twistedCentralizerPoint hσ b ∈
    AlgHom.twistedCentralizerBaseChange σ (twistedCentralizer hσ b) b := Subtype.prop _

/-- A point `x` of the affine group `twistedCentralizer hσ b` corresponds to the image of the
universal point under `x ⊗ id`. -/
theorem coe_twistedCentralizerPointsMulEquiv (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue (Algebra.TensorProduct.map x.ofConv (.id K L))
        (twistedCentralizerPoint hσ b) := by
  rw [twistedCentralizerPoint, mapValue_twistedCentralizerPointsMulEquiv, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- **The coordinate ring is generated by the coordinates of the universal point.** A subalgebra `S`
such that all values of the universal point lie in the image of `S ⊗[K] L` is the whole coordinate
ring. -/
theorem eq_top_of_forall_twistedCentralizerPoint_mem_range
    {S : Subalgebra K (twistedCentralizer hσ b)}
    (hS : ∀ h, (twistedCentralizerPoint hσ b).ofConv h ∈
      (Algebra.TensorProduct.map S.val (.id K L)).range) : S = ⊤ := by
  let ψ := Algebra.TensorProduct.map S.val (.id K L)
  have hψ : Function.Injective ψ :=
    Module.Flat.rTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
  obtain ⟨u, hu⟩ := (AlgHom.mem_mrange_mapValue_iff hψ).2 hS
  have hu_mem : u ∈ AlgHom.twistedCentralizerBaseChange σ S b := by
    have h₁ : ψ.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight :=
      Algebra.TensorProduct.map_comp_includeRight _ _
    have h₂ : ψ.comp (Algebra.TensorProduct.map (.id K S) σ) =
        (Algebra.TensorProduct.map (.id K _) σ).comp ψ :=
      Algebra.TensorProduct.map_comp_map_of_comp_eq_left σ rfl
    have := (AlgHom.mem_twistedCentralizerBaseChange_iff σ).1 (twistedCentralizerPoint_mem hσ b)
    rw [AlgHom.mem_twistedCentralizerBaseChange_iff]
    refine AlgHom.mapValue_injective hψ ?_
    rwa [map_mul, map_mul, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, h₁, h₂,
      ← AlgHom.mapValue_mapValue, hu]
  let r := (twistedCentralizerPointsMulEquiv hσ b S).symm ⟨u, hu_mem⟩
  have hr : AlgHom.mapValue S.val r = toConv (.id K _) := by
    refine (twistedCentralizerPointsMulEquiv hσ b _).injective (Subtype.ext ?_)
    rw [← mapValue_twistedCentralizerPointsMulEquiv, MulEquiv.apply_symm_apply]
    exact hu
  refine Algebra.eq_top_iff.2 fun x ↦ ?_
  have hx : (r.ofConv x : twistedCentralizer hσ b) = x := by
    simpa [AlgHom.mapValue_apply] using congr(($hr).ofConv x)
  exact hx ▸ (r.ofConv x).property

/-- The twisted centralizer is of finite type if `G` is. -/
instance finiteType_twistedCentralizer [Algebra.FiniteType K H] :
    Algebra.FiniteType K (twistedCentralizer hσ b) := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K H›.out
  obtain ⟨M, hM, hsM⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    ((twistedCentralizerPoint hσ b).ofConv '' s) (s.finite_toSet.image _)
  obtain ⟨t, rfl⟩ := Module.Finite.iff_fg.1 hM
  let S := Algebra.adjoin K (t : Set (twistedCentralizer hσ b))
  refine ⟨⟨t, eq_top_of_forall_twistedCentralizerPoint_mem_range hσ b (S := S) fun h ↦ ?_⟩⟩
  have : Algebra.adjoin K (s : Set H) ≤
      (Algebra.TensorProduct.map S.val (.id K L)).range.comap
        (twistedCentralizerPoint hσ b).ofConv := by
    refine Algebra.adjoin_le fun h hh ↦ ?_
    obtain ⟨z, hz⟩ := hsM ⟨h, hh, rfl⟩
    refine ⟨(Submodule.inclusion (Algebra.span_le_adjoin K _)).rTensor L z, Eq.trans ?_ hz⟩
    exact (LinearMap.rTensor_comp_apply L S.val.toLinearMap _ z).symm
  exact this (hs ▸ Algebra.mem_top)

end Representability

section BaseChange

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))

/-- For an `L`-algebra `A`, the homomorphism from the `A`-points of the base change of the twisted
centralizer to those of `G_L` that is induced by `A ⊗[K] L → A`, `a ⊗ l ↦ l a`. -/
private noncomputable def baseChangePointsHom (A : Type u) [CommRing A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] :
    WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] A) →* WithConv (L ⊗[K] H →ₐ[L] A) :=
  (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := A)).toMonoidHom.comp <|
    (AlgHom.mapValue (Algebra.TensorProduct.productMap (.id K A)
      (IsScalarTower.toAlgHom K L A))).comp <|
        (AlgHom.twistedCentralizerBaseChange σ A b).subtype.comp <|
          (twistedCentralizerPointsMulEquiv hσ b A).toMonoidHom.comp
            (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (R := A)).symm.toMonoidHom

/-- The homomorphism `baseChangePointsHom` is natural in the `L`-algebra `A`. -/
private theorem mapValue_baseChangePointsHom {A B : Type u} [CommRing A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] [CommRing B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    (φ : A →ₐ[L] B) (x : WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] A)) :
    AlgHom.mapValue φ (baseChangePointsHom hσ b A x) =
      baseChangePointsHom hσ b B (AlgHom.mapValue φ x) := by
  have h : (φ.restrictScalars K).comp
      (Algebra.TensorProduct.productMap (.id K A) (IsScalarTower.toAlgHom K L A)) =
      (Algebra.TensorProduct.productMap (.id K B) (IsScalarTower.toAlgHom K L B)).comp
        (Algebra.TensorProduct.map (φ.restrictScalars K) (.id K L)) := by
    ext <;> simp
  simp only [baseChangePointsHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Subgroup.subtype_apply]
  rw [AlgHom.mapValue_baseChangePointsMulEquiv, AlgHom.baseChangePointsMulEquiv_symm_mapValue,
    ← mapValue_twistedCentralizerPointsMulEquiv, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
    h]

/-- **The homomorphism from the base change of the twisted centralizer to `G_L`**, as a map of
coordinate rings `L ⊗[K] H → L ⊗[K] K[J_b]`. On points over an `L`-algebra `A` it sends
`g ∈ J_b(A) ⊆ G(A ⊗[K] L)` to its image in `G(A)`
(`mapDomain_toBaseChangeTwistedCentralizer`). -/
noncomputable def toBaseChangeTwistedCentralizer :
    baseChange (K := L) (_root_.CommHopfAlgCat.of K H) ⟶
      baseChange (K := L) (twistedCentralizer hσ b) :=
  homOfPointsMap
    { app A :=
        letI : Algebra K A := Algebra.compHom A (algebraMap K L)
        haveI : IsScalarTower K L A := .of_algebraMap_eq' rfl
        GrpCat.ofHom (baseChangePointsHom hσ b A)
      naturality A B φ := by
        let : Algebra K A := Algebra.compHom A (algebraMap K L)
        have : IsScalarTower K L A := .of_algebraMap_eq' rfl
        let : Algebra K B := Algebra.compHom B (algebraMap K L)
        have : IsScalarTower K L B := .of_algebraMap_eq' rfl
        ext x
        exact (mapValue_baseChangePointsHom hσ b φ.hom x).symm }

/-- The homomorphism `baseChangePointsHom` in terms of the universal point. -/
private theorem baseChangePointsHom_apply_tmul {A : Type u} [CommRing A] [Algebra K A]
    [Algebra L A] [IsScalarTower K L A]
    (x : WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] A)) (l : L) (h : H) :
    (baseChangePointsHom hσ b A x).ofConv (l ⊗ₜ h) =
      l • x.ofConv
        (Algebra.TensorProduct.comm K _ L ((twistedCentralizerPoint hσ b).ofConv h)) := by
  simp only [baseChangePointsHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Subgroup.subtype_apply]
  rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, coe_twistedCentralizerPointsMulEquiv,
    AlgHom.mapValue_mapValue, AlgHom.mapValue_apply]
  congr 1
  rw [ofConv_toConv, AlgHom.comp_apply]
  generalize (twistedCentralizerPoint hσ b).ofConv h = t
  induction t with
  | tmul j m =>
    have : (m ⊗ₜ[K] j : L ⊗[K] twistedCentralizer hσ b) = m • 1 ⊗ₜ j := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
      this, map_smul]
    simp [Algebra.smul_def, mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- On points, `toBaseChangeTwistedCentralizer` is `baseChangePointsHom`. -/
private theorem mapDomain_toBaseChangeTwistedCentralizer_eq {A : Type u} [CommRing A]
    [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    (x : WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] A)) :
    BialgHom.mapDomain (toBaseChangeTwistedCentralizer hσ b).hom x =
      baseChangePointsHom hσ b A x := by
  have hA : ‹Algebra K A› = Algebra.compHom A (algebraMap K L) :=
    Algebra.algebra_ext _ _ fun r ↦ IsScalarTower.algebraMap_apply K L A r
  subst hA
  exact congrArg (fun τ ↦ τ.app (CommAlgCat.of L A) x) (mapPointsFunctor_homOfPointsMap
    (H := baseChange (K := L) (twistedCentralizer hσ b))
    (K := baseChange (K := L) (_root_.CommHopfAlgCat.of K H)) _)

/-- On points over an `L`-algebra `A`, the map `toBaseChangeTwistedCentralizer hσ b` sends
`g ∈ J_b(A)` to the image of `g` under `A ⊗[K] L → A`, `a ⊗ l ↦ l a`. -/
theorem mapDomain_toBaseChangeTwistedCentralizer {A : Type u} [CommRing A] [Algebra K A]
    [Algebra L A] [IsScalarTower K L A]
    (x : WithConv (L ⊗[K] twistedCentralizer hσ b →ₐ[L] A)) :
    BialgHom.mapDomain (toBaseChangeTwistedCentralizer hσ b).hom x =
      AlgHom.baseChangePointsMulEquiv (k := K) (K := L)
        (AlgHom.mapValue
          (Algebra.TensorProduct.productMap (.id K A) (IsScalarTower.toAlgHom K L A))
          (twistedCentralizerPointsMulEquiv hσ b A
            ((AlgHom.baseChangePointsMulEquiv (k := K)).symm x))) :=
  mapDomain_toBaseChangeTwistedCentralizer_eq hσ b x

/-- The map `toBaseChangeTwistedCentralizer hσ b` is the `L`-linear extension of the universal point
of the twisted centralizer. -/
@[simp]
theorem toBaseChangeTwistedCentralizer_tmul (l : L) (h : H) :
    (toBaseChangeTwistedCentralizer hσ b).hom (l ⊗ₜ h) =
      l • Algebra.TensorProduct.comm K _ L ((twistedCentralizerPoint hσ b).ofConv h) := by
  have key := congr(($(mapDomain_toBaseChangeTwistedCentralizer_eq hσ b
    (toConv (.id L _)))).ofConv (l ⊗ₜ h))
  rw [BialgHom.mapDomain_apply_apply] at key
  exact key.trans (baseChangePointsHom_apply_tmul hσ b _ l h)

/-- **Over `L`, the twisted centralizer is a closed subgroup of `G`.** -/
theorem toBaseChangeTwistedCentralizer_surjective :
    Function.Surjective (toBaseChangeTwistedCentralizer hσ b).hom := by
  let R := (toBaseChangeTwistedCentralizer hσ b).hom.toAlgHom.range
  let S : Subalgebra K (twistedCentralizer hσ b) :=
    (R.restrictScalars K).comap Algebra.TensorProduct.includeRight
  have hS : S = ⊤ := by
    refine eq_top_of_forall_twistedCentralizerPoint_mem_range hσ b fun h ↦ ?_
    obtain ⟨C, n, d, hh, hd, hg⟩ :=
      AlgHom.exists_linearIndependent_forall_exists_sum_tmul.{u} hσ b h
    obtain ⟨a, ha⟩ := hg _ _ (twistedCentralizerPoint_mem hσ b)
    have ha_mem (j : Fin n) : a j ∈ S := by
      let T : (Fin n → L) →ₗ[L] L ⊗[K] twistedCentralizer hσ b :=
        Fintype.linearCombination L fun j ↦ 1 ⊗ₜ a j
      have hT : LinearMap.range T ≤ Subalgebra.toSubmodule R := by
        rw [LinearMap.range_eq_map, ← span_flip_eq_top_iff_linearIndependent.2 hd,
          Submodule.map_span_le]
        rintro _ ⟨c, rfl⟩
        refine ⟨1 ⊗ₜ c, (toBaseChangeTwistedCentralizer_tmul hσ b 1 c).trans ?_⟩
        simp [T, ha, Fintype.linearCombination_apply, TensorProduct.smul_tmul', flip]
      change (1 : L) ⊗ₜ[K] a j ∈ R
      simpa [T] using hT ⟨Pi.single j 1, rfl⟩
    exact ⟨∑ j, ⟨a j, ha_mem j⟩ ⊗ₜ d j ⟨h, hh⟩, by simp [ha ⟨h, hh⟩]⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul l j =>
    obtain ⟨y, hy⟩ : (1 : L) ⊗ₜ[K] j ∈ R := (hS ▸ Algebra.mem_top : j ∈ S)
    refine ⟨l • y, (map_smul _ l y).trans ((congrArg (l • ·) hy).trans ?_)⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩

end BaseChange

section Uniqueness

variable {K H L : Type u} [Field K] [Ring H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))
  (J : _root_.CommHopfAlgCat.{u} K)
  (e : ∀ A : CommAlgCat.{u} K,
    HopfAlgebra.points (R := K) (H := J) A ≃* AlgHom.twistedCentralizerBaseChange σ A b)
  (he : ∀ {A B : CommAlgCat.{u} K} (φ : A ⟶ B) (x : HopfAlgebra.points (R := K) (H := J) A),
    AlgHom.mapValue (Algebra.TensorProduct.map φ.hom (.id K L))
      (e A x : WithConv (H →ₐ[K] A ⊗[K] L)) = e B (AlgHom.mapValue (H := J) φ.hom x))

include he in
/-- Points that correspond to the same `g` have images that correspond to the same element. -/
private theorem points_naturality {A B : CommAlgCat.{u} K} (φ : A ⟶ B)
    (x : HopfAlgebra.points (R := K) (H := J) A)
    (y : HopfAlgebra.points (R := K) (H := twistedCentralizer hσ b) A)
    (hxy : e A x = twistedCentralizerPointsMulEquiv hσ b A y) :
    e B (AlgHom.mapValue (H := J) φ.hom x) =
      twistedCentralizerPointsMulEquiv hσ b B
        (AlgHom.mapValue (H := twistedCentralizer hσ b) φ.hom y) :=
  Subtype.ext <| by rw [← he, hxy, mapValue_twistedCentralizerPointsMulEquiv]

/-- An affine group `J` over `K` whose points over every `A` are identified, naturally in `A`, with
the `g ∈ G(A ⊗[K] L)` such that `g b = b σ(g)` is isomorphic to the twisted centralizer of `b`. The
isomorphism matches the points that correspond to the same `g`
(`twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom`). -/
noncomputable def twistedCentralizerIsoOfPoints : twistedCentralizer hσ b ≅ J :=
  isoOfPoints (fun A ↦ AlgHom.twistedCentralizerBaseChange σ A b) e
    (fun A ↦ twistedCentralizerPointsMulEquiv hσ b A) (points_naturality hσ b J e he)

/-- Precomposition with `twistedCentralizerIsoOfPoints` sends a point of `J` to the point of the
twisted centralizer that corresponds to the same `g ∈ G(A ⊗[K] L)`. -/
theorem twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom
    (A : CommAlgCat.{u} K) (x : HopfAlgebra.points (R := K) (H := J) A) :
    twistedCentralizerPointsMulEquiv hσ b A (toConv (x.ofConv.comp
      ((twistedCentralizerIsoOfPoints hσ b J e he).hom.hom : twistedCentralizer hσ b →ₐ[K] J))) =
        e A x := by
  unfold twistedCentralizerIsoOfPoints
  exact apply_comp_isoOfPoints_hom_self
    (fun A ↦ AlgHom.twistedCentralizerBaseChange σ A b) e
    (fun A ↦ twistedCentralizerPointsMulEquiv hσ b A) (points_naturality hσ b J e he) A x

end Uniqueness

/-- If `L / K` is finite, the twisted centralizer of `b` is isomorphic to the closed subgroup
`sigmaCentralizer σ b` of the Weil restriction of `G_L`. -/
noncomputable def twistedCentralizerIsoSigmaCentralizer {K H L : Type u} [Field K] [CommRing H]
    [HopfAlgebra K H] [Field L] [Algebra K L] [Module.Finite K L] {σ : L →ₐ[K] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L)) :
    twistedCentralizer hσ b ≅ sigmaCentralizer σ b :=
  twistedCentralizerIsoOfPoints hσ b _
    (fun A ↦ (sigmaCentralizerPointsMulEquiv σ b A).trans
      (.subgroupCongr (AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup σ b).symm))
    fun φ x ↦ mapValue_sigmaCentralizerPointsMulEquiv σ b φ.hom x

end TauCeti.CommHopfAlgCat
