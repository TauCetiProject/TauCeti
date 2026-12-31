/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.Free
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Algebra.Epi
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RepresentationTheory.Character.Basic

/-!
# Intertwiners under scalar extension

Let `ρ` and `σ` be representations of a monoid `G` over a commutative ring `K`, with `ρ` finitely
generated over the group algebra `K[G]`, and let `L` be a commutative `K`-algebra that is free as
a `K`-module (for instance any field extension of a field `K`). Then scalar extension commutes
with the space of intertwining maps:

```text
L ⊗[K] Hom_G(V, W) ≃ Hom_G(L ⊗[K] V, L ⊗[K] W)
```

(`Representation.intertwiningMapBaseChangeEquivOfFree`). The monoid `G` need not be finite, `V`
need not be finitely generated over `K`, and `W` is arbitrary. Fix a `K`-basis `(bᵢ)` of `L`. An
`L`-linear intertwiner `F : L ⊗ V → L ⊗ W` is determined by the vectors `F (1 ⊗ v)`, and the
`i`-th coordinate `fᵢ v` of `F (1 ⊗ v)` in the decomposition `L ⊗ W = ⊕ᵢ bᵢ ⊗ W` is an
intertwiner `fᵢ : V → W`, because the group acts on these coordinates. Only finitely many `fᵢ`
are nonzero, since an intertwiner is determined by its values on finitely many generators, and
`F` is the image of `∑ bᵢ ⊗ fᵢ`. Over a field this is Colmez–Dospinescu–Nizioł's base change of
`Hom` for finitely generated group-algebra modules.

Over a field `K`, the dimension of every intertwiner space whose source is finitely generated over
`K[G]` is therefore unchanged by any nonzero commutative `K`-algebra `L`
(`Representation.finrank_intertwiningMap_baseChange`).

When `ρ` is finitely generated and projective over `K[G]`, the same comparison map is an
isomorphism for every commutative `K`-algebra `L`, without freeness; for instance, for the residue
field of a local ring `K` (`Representation.intertwiningMapBaseChangeEquivOfProjective`).

It is also an isomorphism for every flat `K`-algebra `L` if `V` is finitely presented over `K` and
the intertwiners `V → W` are cut out by finitely many elements of `G`
(`Representation.intertwiningMapBaseChangeEquivOfFlat`).

For representations of a finite group on finitely generated free modules over a subring `K` of a
field `L`, the dimension of the intertwiner space over `L` is computed by the characters over `K`
(`Representation.sum_character_mul_character_inv_eq_card_mul_finrank_baseChange`).

## Main results

* `Representation.intertwiningMapBaseChangeEquivOfFree`: free scalar extension commutes with
  intertwiner spaces out of a finitely generated representation, for any monoid, with
  `intertwiningMapBaseChangeEquivOfFree_tmul` and
  `intertwiningMapBaseChangeEquivOfFree_symm_baseChange`.
* `Representation.IntertwiningMap.contract`: the contraction of an intertwining map between scalar
  extensions against a functional on `L`, an intertwining map between the original representations.
* `Representation.IntertwiningMap.comp_baseChange_eq_baseChange_comp`: a commutation relation with
  all intertwining maps, such as centrality of an endomorphism, survives projective scalar
  extension.
* `Representation.IntertwiningMap.comp_baseChange_eq_baseChange_comp_of_field`: such a relation
  survives every scalar extension, projective or not, if `K` acts on the target through a field.
* `Representation.finrank_intertwiningMap_baseChange`: over a field, the dimension of the
  intertwiner space from a finitely generated representation is unchanged by scalar extension.
* `Representation.intertwiningMapBaseChangeEquivOfProjective`: arbitrary scalar extension commutes
  with intertwiner spaces out of a finitely generated projective representation.
* `Representation.finrank_intertwiningMap_baseChange_of_projective`: the rank of such an
  intertwiner space is unchanged by scalar extension to a nonzero algebra, when the intertwiner
  space is free over `K`.
* `Representation.finrank_intertwiningMap_baseChange_eq_of_projective`: over a principal ideal
  domain, intertwiners out of a projective lattice into a lattice have the same rank on every
  fibre.
* `Representation.intertwiningMapBaseChangeEquivOfFlat`: flat scalar extension commutes with
  intertwiner spaces out of a representation on a finitely presented module, if finitely many
  elements of the monoid suffice to test intertwiners. A spanning condition for this is in
  `Representation.isIntertwiningMap_of_forall_mem_span`.
* `Representation.toLinearMap_mem_span_image_baseChangeHom`: under the same conditions, the
  intertwiners between the scalar extensions are linear combinations of scalar extensions of
  intertwiners.
* `Representation.sum_character_mul_character_inv_eq_card_mul_finrank_baseChange`: the pairing of
  the characters of two lattices is `|G|` times the dimension of the intertwiner space over a field
  containing the coefficient ring.

## References

* P. Colmez, G. Dospinescu, and W. Nizioł, *Factorisation de la cohomologie étale p-adique
  de la tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.6, p. 12.
-/

public section

open TensorProduct

open scoped MonoidAlgebra

namespace Representation

section Contraction

variable {K L G V W : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [Monoid G]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- **The contraction of an intertwining map between scalar extensions.** For an intertwiner
`F : L ⊗ V → L ⊗ W` and a `K`-linear functional `φ` on `L`, this is the intertwiner `V → W` sending
`v` to the image of `F (1 ⊗ v)` under `a ⊗ w ↦ φ a • w`. No basis of `L` is chosen; for the
coordinate functionals of a basis one gets the coordinates of `F`. -/
noncomputable def IntertwiningMap.contract {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (Representation.baseChange L ρ) (Representation.baseChange L σ))
    (φ : Module.Dual K L) : IntertwiningMap ρ σ where
  toLinearMap := LinearMap.tensorComponent φ ∘ₗ (_root_.TensorProduct.comm K L W).toLinearMap ∘ₗ
    F.toLinearMap.restrictScalars K ∘ₗ TensorProduct.mk K L V 1
  isIntertwining' g := by
    ext v
    have h := IntertwiningMap.isIntertwining _ _ F g (1 ⊗ₜ[K] v)
    simp only [baseChange_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_eq_lTensor] at h
    simp [h, ← LinearMap.rTensor_comm]

/-- The contraction of `F` against `φ` sends `v` to the image of `F (1 ⊗ v)` under
`a ⊗ w ↦ φ a • w`, written as the contraction `LinearMap.tensorComponent φ` of `W ⊗ L` after the
swap of the factors. -/
@[simp]
theorem IntertwiningMap.contract_apply {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (Representation.baseChange L ρ) (Representation.baseChange L σ))
    (φ : Module.Dual K L) (v : V) :
    F.contract φ v =
      LinearMap.tensorComponent φ (_root_.TensorProduct.comm K L W (F (1 ⊗ₜ[K] v))) :=
  (rfl)

/-- **Commutation relations with intertwining maps survive projective scalar extension.** Let `c`
and `d` be intertwining endomorphisms of `ρ` and `σ` with `f ∘ c = d ∘ f` for every intertwining map
`f : ρ → σ`. If `L` is projective over `K`, for instance free, then `F ∘ (L ⊗ c) = (L ⊗ d) ∘ F` for
every intertwining map `F` between the scalar extensions. For `ρ = σ` and `c = d` this says that the
scalar extension of a central endomorphism is central. No finiteness of `ρ` is needed, since the
relation can be checked on the contractions of `F` against the functionals on `L`. -/
theorem IntertwiningMap.comp_baseChange_eq_baseChange_comp [Module.Projective K L]
    {ρ : Representation K G V} {σ : Representation K G W} {c : IntertwiningMap ρ ρ}
    {d : IntertwiningMap σ σ} (h : ∀ f : IntertwiningMap ρ σ, f.comp c = d.comp f)
    (F : IntertwiningMap (Representation.baseChange L ρ) (Representation.baseChange L σ)) :
    F.comp (c.baseChange L) = (d.baseChange L).comp F := by
  refine IntertwiningMap.ext <| TensorProduct.AlgebraTensorModule.curry_injective <|
    LinearMap.ext_ring <| LinearMap.ext fun v ↦ (_root_.TensorProduct.comm K L W).injective <|
      TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  have hv : F.contract φ (c v) = d (F.contract φ v) := congr($(h (F.contract φ)) v)
  simpa [LinearMap.baseChange_eq_lTensor,
    ← LinearMap.rTensor_comm] using hv

end Contraction

/-- **Over a field, commutation relations with intertwining maps survive every scalar extension.**
Let `c` and `d` be intertwining endomorphisms of `ρ` and `σ` with `f ∘ c = d ∘ f` for every
intertwining map `f : ρ → σ`. If the commutative ring `K` acts on the space of `σ` through a field
`E`, then `F ∘ (L ⊗ c) = (L ⊗ d) ∘ F` for every intertwining map `F` between the scalar extensions
to any `K`-algebra `L`. For `ρ = σ` and `c = d` this says that the scalar extension of a central
endomorphism is central. In `IntertwiningMap.comp_baseChange_eq_baseChange_comp` there is no field
`E`, but `L` is projective over `K`. The action of `E` need not commute with `σ`. -/
theorem IntertwiningMap.comp_baseChange_eq_baseChange_comp_of_field {K L G V W : Type*}
    [CommRing K] [Semiring L] [Algebra K L] [Monoid G] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (E : Type*) [Field E] [Algebra K E] [Module E W]
    [IsScalarTower K E W] {ρ : Representation K G V} {σ : Representation K G W}
    {c : IntertwiningMap ρ ρ} {d : IntertwiningMap σ σ}
    (h : ∀ f : IntertwiningMap ρ σ, f.comp c = d.comp f)
    (F : IntertwiningMap (Representation.baseChange L ρ) (Representation.baseChange L σ)) :
    F.comp (c.baseChange L) = (d.baseChange L).comp F := by
  -- The structure map `K → E` factors through the residue field `A` at its kernel, and `K → A` is
  -- an epimorphism. So every `K`-linear endomorphism of `W` is `A`-linear.
  let p := RingHom.ker (algebraMap K E)
  have : p.IsPrime := RingHom.ker_isPrime _
  let A := p.ResidueField
  let ι : A →ₐ[K] E := Ideal.ResidueField.liftₐ p (Algebra.ofId K E) le_rfl fun x hx ↦
    IsUnit.mk0 _ hx
  have : Algebra.IsEpi (Localization.AtPrime p) A :=
    Algebra.isEpi_of_surjective_algebraMap _ _ IsLocalRing.residue_surjective
  have : Algebra.IsEpi K A := .trans K (Localization.AtPrime p) A
  let : Module A W := Module.compHom W ι.toRingHom
  have : IsScalarTower K A W := .of_algebraMap_smul fun r w ↦
    (congrArg (· • w) (ι.commutes r)).trans (algebraMap_smul E r w)
  -- As `A ⊗ L` is free over `A`, its functionals `φ` separate the vectors of
  -- `L ⊗[K] W ≃ W ⊗[A] (A ⊗[K] L)`, by contractions `T φ` to `W`.
  let e : L ⊗[K] W ≃ₗ[K] W ⊗[A] (A ⊗[K] L) := (_root_.TensorProduct.comm K L W).trans
    ((AlgebraTensorModule.cancelBaseChange K A A W L).symm.restrictScalars K)
  let T (φ : Module.Dual A (A ⊗[K] L)) : L ⊗[K] W →ₗ[K] W :=
    (LinearMap.tensorComponent φ).restrictScalars K ∘ₗ e.toLinearMap
  have hT (φ) (f : W →ₗ[K] W) (x : L ⊗[K] W) : T φ (f.baseChange L x) = f (T φ x) := by
    induction x with
    | tmul a w => simp [T, e, Algebra.IsEpi.linearMap_map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine IntertwiningMap.ext <| TensorProduct.AlgebraTensorModule.curry_injective <|
    LinearMap.ext_ring <| LinearMap.ext fun v ↦ e.injective <|
      TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  -- The relation holds for the intertwining map `v ↦ T φ (F (1 ⊗ v))`.
  let f : IntertwiningMap ρ σ :=
    ⟨T φ ∘ₗ F.toLinearMap.restrictScalars K ∘ₗ TensorProduct.mk K L V 1, fun g ↦
      LinearMap.ext fun v ↦ by
        have hF := IntertwiningMap.isIntertwining _ _ F g (1 ⊗ₜ[K] v)
        rw [baseChange_apply, LinearMap.baseChange_tmul, baseChange_apply] at hF
        simp [hF, hT]⟩
  have hf : T φ (F (1 ⊗ₜ c v)) = d (T φ (F (1 ⊗ₜ v))) := congr($(h f) v)
  simpa [T] using hf.trans (hT φ d.toLinearMap _).symm

section Intertwiner

variable {K L G V W : Type*} [CommRing K] [CommRing L] [Algebra K L] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The `L`-linear extension of `f ↦ L ⊗ f` to `L ⊗[K] Hom_K(V, W)`, restricted to the
intertwiners. -/
private noncomputable def intertwiningMapBaseChangeLinearMap (ρ : Representation K G V)
    (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ →ₗ[L] L ⊗[K] V →ₗ[L] L ⊗[K] W :=
  (LinearMap.baseChangeHom K L V W ∘ₗ IntertwiningMap.toLinearMapl ρ σ).liftBaseChange L

private theorem intertwiningMapBaseChangeLinearMap_tmul (ρ : Representation K G V)
    (σ : Representation K G W) (a : L) (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeLinearMap ρ σ (a ⊗ₜ[K] f) = a • f.toLinearMap.baseChange L := by
  simp [intertwiningMapBaseChangeLinearMap]

/-- Scalar extension of intertwining maps, `a ⊗ f ↦ a • (L ⊗ f)`, as an `L`-linear map. -/
private noncomputable def intertwiningMapBaseChangeHom (ρ : Representation K G V)
    (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ →ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) where
  toFun x :=
    { toLinearMap := intertwiningMapBaseChangeLinearMap ρ σ x
      isIntertwining' g := by
        induction x using TensorProduct.inductionOn with
        | tmul a f =>
          rw [intertwiningMapBaseChangeLinearMap_tmul, LinearMap.smul_comp, LinearMap.comp_smul,
            ← IntertwiningMap.toLinearMap_baseChange f L]
          exact congrArg (a • ·) ((f.baseChange L).isIntertwining' g)
        | add x y hx hy => rw [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy] }
  map_add' x y := IntertwiningMap.ext (map_add _ x y)
  map_smul' a x := IntertwiningMap.ext (map_smul _ a x)

private theorem toLinearMap_intertwiningMapBaseChangeHom (ρ : Representation K G V)
    (σ : Representation K G W) (x : L ⊗[K] IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeHom ρ σ x).toLinearMap = intertwiningMapBaseChangeLinearMap ρ σ x :=
  rfl

/-- In a `K`-basis `b` of `L`, the `i`-th coordinate of the image of `1 ⊗ v` under the
intertwiner attached to `x` is the `i`-th coordinate of `x`, evaluated at `v`. -/
private theorem equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul {ι : Type*}
    [DecidableEq ι] (b : Module.Basis ι K L) (ρ : Representation K G V) (σ : Representation K G W)
    (x : L ⊗[K] IntertwiningMap ρ σ) (v : V) (i : ι) :
    equivFinsuppOfBasisLeft b (intertwiningMapBaseChangeHom ρ σ x (1 ⊗ₜ[K] v)) i =
      equivFinsuppOfBasisLeft b x i v := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    rw [← IntertwiningMap.toLinearMap_apply, toLinearMap_intertwiningMapBaseChangeHom,
      intertwiningMapBaseChangeLinearMap_tmul]
    simp [smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- The `i`-th coordinate, in a `K`-basis `b` of `L`, of an intertwiner `F : L ⊗ V → L ⊗ W`
restricted to `V`: the intertwiner `v ↦ (F (1 ⊗ v))ᵢ`. -/
private noncomputable def coordIntertwiningMap {ι : Type*} (b : Module.Basis ι K L)
    {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) (i : ι) : IntertwiningMap ρ σ :=
  F.contract (b.coord i)

private theorem coordIntertwiningMap_apply {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) {ρ : Representation K G V} {σ : Representation K G W}
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) (i : ι) (v : V) :
    coordIntertwiningMap b F i v = equivFinsuppOfBasisLeft b (F (1 ⊗ₜ[K] v)) i := by
  rw [coordIntertwiningMap, IntertwiningMap.contract_apply, equivFinsuppOfBasisLeft_apply,
    LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lTensor_comm, TensorProduct.rid_comm]

/-- If `ρ` is finitely generated over `K[G]`, only finitely many coordinates of an intertwiner
`L ⊗ V → L ⊗ W` are nonzero: each coordinate is determined by its values on a finite generating
family. -/
private theorem finite_support_coordIntertwiningMap {ι : Type*}
    (b : Module.Basis ι K L) {ρ : Representation K G V} {σ : Representation K G W}
    [Module.Finite K[G] ρ.asModule] (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) :
    (Function.support (coordIntertwiningMap b F)).Finite := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K[G]) (M := ρ.asModule)
  -- `ρ.asModule` is `V`, so the generators `s j` are read in `V` as in
  -- `IntertwiningMap.equivLinearMapAsModule_apply`.
  refine (Finset.univ.biUnion fun j ↦
    (equivFinsuppOfBasisLeft b (F (1 ⊗ₜ[K] (s j : V)))).support).finite_toSet.subset
    fun i hi ↦ ?_
  contrapose hi
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
    Finset.mem_coe, Finsupp.mem_support_iff, not_exists, not_not] at hi
  rw [Function.notMem_support, ← (IntertwiningMap.equivLinearMapAsModule ρ σ).map_eq_zero_iff]
  refine LinearMap.ext_on_range hs fun j ↦ ?_
  rw [IntertwiningMap.equivLinearMapAsModule_apply, LinearMap.zero_apply]
  exact (coordIntertwiningMap_apply b F i (s j)).trans (hi j)

private theorem intertwiningMapBaseChangeHom_bijective [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    Function.Bijective (intertwiningMapBaseChangeHom (L := L) ρ σ) := by
  classical
  let b := Module.Free.chooseBasis K L
  -- Both directions compare coordinates in the basis `b` (`equivFinsuppOfBasisLeft`).
  refine ⟨fun x y hxy ↦ (equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun i ↦
    IntertwiningMap.ext <| LinearMap.ext fun v ↦ ?_, fun F ↦ ?_⟩
  · simp only [IntertwiningMap.coe_toLinearMap,
      ← equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul, hxy]
  · let c := Finsupp.ofSupportFinite _ (finite_support_coordIntertwiningMap b F)
    refine ⟨(equivFinsuppOfBasisLeft b).symm c, IntertwiningMap.ext <|
      TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_⟩
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg (a • ·) ((equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun i ↦ ?_)
    simp only [IntertwiningMap.coe_toLinearMap,
      equivFinsuppOfBasisLeft_intertwiningMapBaseChangeHom_one_tmul, LinearEquiv.apply_symm_apply]
    simp [c, coordIntertwiningMap_apply]

/-- **Free scalar extension commutes with intertwiner spaces.** For representations `ρ` and `σ`
of a monoid over a commutative ring `K`, with `ρ` finitely generated over the group algebra
`K[G]`, and a commutative `K`-algebra `L` that is free over `K`, the map `a ⊗ f ↦ a • (L ⊗ f)`
identifies `L ⊗[K] Hom_G(ρ, σ)` with the intertwining maps between the base changes. The monoid
need not be finite, and the target `σ` is arbitrary. -/
noncomputable def intertwiningMapBaseChangeEquivOfFree [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  LinearEquiv.ofBijective _ (intertwiningMapBaseChangeHom_bijective ρ σ)

/-- Scalar extension of the intertwiner space sends a pure tensor to the corresponding scalar
multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFree_tmul [Module.Free K L] (ρ : Representation K G V)
    (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] (a : L) (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeEquivOfFree ρ σ (a ⊗ₜ[K] f) = a • f.baseChange L :=
  IntertwiningMap.ext <| by
    simp [intertwiningMapBaseChangeEquivOfFree, toLinearMap_intertwiningMapBaseChangeHom,
      intertwiningMapBaseChangeLinearMap_tmul]

/-- The inverse of the scalar extension of the intertwiner space sends a base-changed intertwining
map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFree_symm_baseChange [Module.Free K L]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Finite K[G] ρ.asModule]
    (f : IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeEquivOfFree ρ σ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquivOfFree_tmul, one_smul]

/-! ### Flat scalar extension

If `V` is finitely presented over `K`, then `L ⊗ Hom_K(V, W) ≃ Hom_L(L ⊗ V, L ⊗ W)` for flat `L`,
and the intertwiners are the common kernel of the intertwining defects `f ↦ σ t ∘ f - f ∘ ρ t`,
which flat scalar extension preserves if there are finitely many of them. For a finite monoid all
elements can be used. -/

section Flat

variable [Module.Flat K L] [Module.FinitePresentation K V] {ρ : Representation K G V}
  {σ : Representation K G W}

private theorem intertwiningMapBaseChangeHom_bijective_of_flat {T : Set G} (hT : T.Finite)
    (h : ∀ f : V →ₗ[K] W, (∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) → ρ.IsIntertwiningMap σ f) :
    Function.Bijective (intertwiningMapBaseChangeHom (L := L) ρ σ) := by
  have : Finite T := hT.to_subtype
  let i := IntertwiningMap.toLinearMapl ρ σ
  have hb := Module.FinitePresentation.isBaseChange_map K V W L
  let c := hb.equiv
  have hc (a : L) (f : V →ₗ[K] W) : c (a ⊗ₜ f) = a • f.baseChange L := by
    simp [c, IsBaseChange.equiv_tmul]
  have hci (x : L ⊗[K] IntertwiningMap ρ σ) :
      intertwiningMapBaseChangeLinearMap ρ σ x = c (i.lTensor L x) := by
    induction x with
    | tmul a f => rw [intertwiningMapBaseChangeLinearMap_tmul, LinearMap.lTensor_tmul, hc,
        IntertwiningMap.toLinearMapl_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun x y hxy ↦ ?_, fun F ↦ ?_⟩
  · refine (c.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := L) i
      (IntertwiningMap.toLinearMap_injective ρ σ))) ?_
    have h := congrArg IntertwiningMap.toLinearMap hxy
    rwa [toLinearMap_intertwiningMapBaseChangeHom, toLinearMap_intertwiningMapBaseChangeHom, hci,
      hci] at h
  -- The intertwiners are the common kernel of the intertwining defects at the elements of `T`.
  obtain ⟨y, hy⟩ : c.symm F.toLinearMap ∈ LinearMap.range (i.range.subtype.lTensor L) := by
    refine TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero
      (fun t : T ↦ intertwiningDefectAt ρ σ t) (Q := ⊤)
      (fun f _ hf ↦ ?_)
      (LinearMap.lTensor_surjective L (LinearMap.range_eq_top.1 (Submodule.range_subtype ⊤)) _)
      fun t ↦ c.injective ?_
    · exact ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f
        (h f fun t ht ↦ intertwiningDefectAt_eq_zero_iff.1 (hf ⟨t, ht⟩)).isIntertwining,
          LinearMap.ext fun v ↦ by
            rw [IntertwiningMap.toLinearMapl_apply, IntertwiningMap.toLinearMap_apply,
              LinearMap.toIntertwiningMap]⟩
    · rw [← intertwiningDefectAt_homBaseChangeEquiv hb, map_zero, LinearEquiv.apply_symm_apply]
      exact intertwiningDefectAt_eq_zero_iff.2 (F.isIntertwining' t)
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective L i.surjective_rangeRestrict y
  refine ⟨x, IntertwiningMap.ext ?_⟩
  rw [toLinearMap_intertwiningMapBaseChangeHom, hci, ← c.apply_symm_apply F.toLinearMap, ← hy,
    ← LinearMap.lTensor_comp_apply, LinearMap.subtype_comp_codRestrict]

/-- **Flat scalar extension commutes with intertwiner spaces.** Let `ρ` and `σ` be representations
of a monoid over a commutative ring `K`, with `ρ` on a finitely presented module, and let `T` be a
finite subset of the monoid such that every `K`-linear map which commutes with the elements of `T`
is an intertwining map. Then for every flat commutative `K`-algebra `L` the map
`a ⊗ f ↦ a • (L ⊗ f)` identifies `L ⊗[K] Hom_G(ρ, σ)` with the intertwining maps between the base
changes. -/
noncomputable def intertwiningMapBaseChangeEquivOfFlat {T : Set G} (hT : T.Finite)
    (h : ∀ f : V →ₗ[K] W, (∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) → ρ.IsIntertwiningMap σ f) :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  LinearEquiv.ofBijective _ (intertwiningMapBaseChangeHom_bijective_of_flat hT h)

/-- The flat scalar extension of the intertwiner space sends a pure tensor to the corresponding
scalar multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFlat_tmul {T : Set G} (hT : T.Finite)
    (h : ∀ f : V →ₗ[K] W, (∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) → ρ.IsIntertwiningMap σ f) (a : L)
    (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeEquivOfFlat hT h (a ⊗ₜ[K] f) = a • f.baseChange L :=
  IntertwiningMap.ext <| by
    simp [intertwiningMapBaseChangeEquivOfFlat, toLinearMap_intertwiningMapBaseChangeHom,
      intertwiningMapBaseChangeLinearMap_tmul]

/-- The inverse of the flat scalar extension of the intertwiner space sends a base-changed
intertwining map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfFlat_symm_baseChange {T : Set G} (hT : T.Finite)
    (h : ∀ f : V →ₗ[K] W, (∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) → ρ.IsIntertwiningMap σ f)
    (f : IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeEquivOfFlat hT h).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquivOfFlat_tmul, one_smul]

/-- Under the hypotheses of `intertwiningMapBaseChangeEquivOfFlat`, every intertwining map between
the base changes is a linear combination of base changes of intertwining maps. -/
theorem toLinearMap_mem_span_image_baseChangeHom {T : Set G} (hT : T.Finite)
    (h : ∀ f : V →ₗ[K] W, (∀ t ∈ T, f ∘ₗ ρ t = σ t ∘ₗ f) → ρ.IsIntertwiningMap σ f)
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) :
    F.toLinearMap ∈ Submodule.span L
      (LinearMap.baseChangeHom K L V W '' LinearMap.range (IntertwiningMap.toLinearMapl ρ σ)) := by
  obtain ⟨x, rfl⟩ := (intertwiningMapBaseChangeEquivOfFlat hT h).surjective F
  induction x with
  | tmul a f =>
    rw [intertwiningMapBaseChangeEquivOfFlat_tmul, IntertwiningMap.toLinearMap_smul,
      IntertwiningMap.toLinearMap_baseChange]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨f, rfl⟩, rfl⟩)
  | add x y hx hy =>
    rw [map_add, ← IntertwiningMap.toLinearMapl_apply, map_add]
    exact add_mem hx hy

end Flat

/-! ### Projective source

For a source that is finitely generated and projective over `K[G]` the comparison map is bijective
for every commutative `K`-algebra `L`, flat or not. -/

section Projective

variable {ρ : Representation K G V} (σ : Representation K G W)

/-- For a `K[G]`-linear functional `θ` on `V`, the linear map sending `w : W` to the intertwiner
`v ↦ θ(v) • w`. -/
private noncomputable def smulRightIntertwiningMap (θ : ρ.asModule →ₗ[K[G]] K[G]) :
    W →ₗ[K] IntertwiningMap ρ σ where
  toFun w := (IntertwiningMap.equivLinearMapAsModule ρ σ).symm
    (θ.smulRight (σ.asModuleEquiv.symm w))
  map_add' w w' := by
    rw [← map_add, map_add]
    exact congrArg _ (LinearMap.ext fun v ↦ smul_add _ _ _)
  map_smul' c w := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (LinearMap.ext fun v ↦ ?_)
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul]
    exact smul_comm _ _ _

private theorem smulRightIntertwiningMap_apply (θ : ρ.asModule →ₗ[K[G]] K[G]) (w : W) (v : V) :
    smulRightIntertwiningMap σ θ w v = σ.asAlgebraHom (θ (ρ.asModuleEquiv.symm v)) w :=
  (IntertwiningMap.equivLinearMapAsModule_symm_apply _ _).trans <| by
    rw [LinearMap.smulRight_apply, asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]

/-- The scalar extension of `w ↦ (v ↦ θ(v) • w)`, compared with the action of `θ(v) ∈ K[G]` on
`L ⊗ W`. -/
private theorem intertwiningMapBaseChangeHom_smulRightIntertwiningMap
    (θ : ρ.asModule →ₗ[K[G]] K[G]) (y : L ⊗[K] W) (v : V) :
    intertwiningMapBaseChangeHom ρ σ ((smulRightIntertwiningMap σ θ).baseChange L y)
        (1 ⊗ₜ[K] v) =
      (σ.asAlgebraHom (θ (ρ.asModuleEquiv.symm v))).baseChange L y := by
  rw [← IntertwiningMap.toLinearMap_apply, toLinearMap_intertwiningMapBaseChangeHom]
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    rw [LinearMap.baseChange_tmul, intertwiningMapBaseChangeLinearMap_tmul]
    simp [smul_tmul', smulRightIntertwiningMap_apply]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add]

/-- An intertwiner between scalar extensions commutes with the action of `K[G]`. -/
private theorem map_asAlgebraHom_baseChange
    (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) (r : K[G]) (x : L ⊗[K] V) :
    F ((ρ.asAlgebraHom r).baseChange L x) = (σ.asAlgebraHom r).baseChange L (F x) := by
  rw [← asAlgebraHom_baseChange_mapAlgHom, ← asAlgebraHom_baseChange_mapAlgHom]
  exact (IntertwiningMap.equivLinearMapAsModule _ _ F).map_smul _ x

variable (ρ)

private theorem intertwiningMapBaseChangeHom_bijective_of_projective
    [Module.Finite K[G] ρ.asModule] [Module.Projective K[G] ρ.asModule] :
    Function.Bijective (intertwiningMapBaseChangeHom (L := L) ρ σ) := by
  -- A finite dual basis: `v = ∑ i, θ i v • s i`.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' K[G] ρ.asModule
  obtain ⟨t, ht⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let θ (i : Fin n) : ρ.asModule →ₗ[K[G]] K[G] := LinearMap.proj i ∘ₗ t
  let s (i : Fin n) : V := ρ.asModuleEquiv (π fun j ↦ if i = j then 1 else 0)
  have hs (v : V) : ∑ i, ρ.asAlgebraHom (θ i (ρ.asModuleEquiv.symm v)) (s i) = v := by
    have h := LinearMap.congr_fun ht (ρ.asModuleEquiv.symm v)
    rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ, LinearMap.id_apply] at h
    have h' := congrArg ρ.asModuleEquiv h
    rw [map_sum, LinearEquiv.apply_symm_apply] at h'
    exact h'
  -- The inverse sends `F` to `∑ i, (v ↦ θ i v • F (1 ⊗ s i))`.
  let Ψ (F : IntertwiningMap (baseChange L ρ) (baseChange L σ)) : L ⊗[K] IntertwiningMap ρ σ :=
    ∑ i, (smulRightIntertwiningMap σ (θ i)).baseChange L (F (1 ⊗ₜ[K] s i))
  refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun x ↦ ?_, fun F ↦ ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul a f =>
      have hf : ∑ i, smulRightIntertwiningMap σ (θ i) (f (s i)) = f := by
        refine IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
        have hfs (r : K[G]) (x : V) : f (ρ.asAlgebraHom r x) = σ.asAlgebraHom r (f x) :=
          (IntertwiningMap.equivLinearMapAsModule ρ σ f).map_smul r x
        rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.coe_toLinearMap,
          IntertwiningMap.sum_apply]
        simp only [smulRightIntertwiningMap_apply, ← hfs]
        rw [← map_sum, hs]
      have h1 (i : Fin n) : intertwiningMapBaseChangeHom ρ σ (a ⊗ₜ[K] f) (1 ⊗ₜ[K] s i) =
          a ⊗ₜ[K] f (s i) := by
        rw [← IntertwiningMap.toLinearMap_apply, toLinearMap_intertwiningMapBaseChangeHom,
          intertwiningMapBaseChangeLinearMap_tmul]
        simp [smul_tmul']
      simp only [Ψ, h1, LinearMap.baseChange_tmul, ← tmul_sum, hf]
    | add x y hx hy =>
      rw [map_add]
      simp only [Ψ, IntertwiningMap.coe_add, Pi.add_apply, map_add,
        Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
  · refine IntertwiningMap.ext (TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_)
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg (a • ·) ?_
    simp only [IntertwiningMap.coe_toLinearMap, Ψ, map_sum]
    rw [IntertwiningMap.sum_apply]
    simp only [intertwiningMapBaseChangeHom_smulRightIntertwiningMap,
      ← map_asAlgebraHom_baseChange, LinearMap.baseChange_tmul]
    rw [← map_sum, ← tmul_sum, hs]

/-- **Scalar extension commutes with intertwiner spaces out of a projective representation.** For
representations `ρ` and `σ` of a monoid over a commutative ring `K`, with `ρ` finitely generated
and projective over the group algebra `K[G]`, and any commutative `K`-algebra `L`, the map
`a ⊗ f ↦ a • (L ⊗ f)` identifies `L ⊗[K] Hom_G(ρ, σ)` with the intertwining maps between the base
changes. Unlike in `Representation.intertwiningMapBaseChangeEquivOfFree`, the algebra `L` need not
be flat: it may be a residue field of `K`. -/
noncomputable def intertwiningMapBaseChangeEquivOfProjective
    [Module.Finite K[G] ρ.asModule] [Module.Projective K[G] ρ.asModule] :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  LinearEquiv.ofBijective _ (intertwiningMapBaseChangeHom_bijective_of_projective ρ σ)

/-- The scalar extension of the intertwiner space out of a projective representation sends a pure
tensor to the corresponding scalar multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfProjective_tmul
    [Module.Finite K[G] ρ.asModule] [Module.Projective K[G] ρ.asModule] (a : L)
    (f : IntertwiningMap ρ σ) :
    intertwiningMapBaseChangeEquivOfProjective ρ σ (a ⊗ₜ[K] f) = a • f.baseChange L :=
  IntertwiningMap.ext <| by
    simp [intertwiningMapBaseChangeEquivOfProjective, toLinearMap_intertwiningMapBaseChangeHom,
      intertwiningMapBaseChangeLinearMap_tmul]

/-- The inverse of the scalar extension of the intertwiner space out of a projective representation
sends a base-changed intertwining map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquivOfProjective_symm_baseChange
    [Module.Finite K[G] ρ.asModule] [Module.Projective K[G] ρ.asModule]
    (f : IntertwiningMap ρ σ) :
    (intertwiningMapBaseChangeEquivOfProjective ρ σ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquivOfProjective_tmul, one_smul]

/-- **Intertwiner ranks out of a projective representation are unchanged by scalar extension.** If
`ρ` is finitely generated and projective over `K[G]` and the space of intertwiners `Hom_G(ρ, σ)` is
free over `K`, then the intertwiner space of the base changes to any nonzero commutative
`K`-algebra `L` has the same rank over `L`. For `K` a discrete valuation ring this compares the
reduction and the generic fibre of a lattice. -/
theorem finrank_intertwiningMap_baseChange_of_projective [Nontrivial L]
    [Module.Finite K[G] ρ.asModule] [Module.Projective K[G] ρ.asModule]
    [Module.Free K (IntertwiningMap ρ σ)] :
    Module.finrank L (IntertwiningMap (baseChange L ρ) (baseChange L σ)) =
      Module.finrank K (IntertwiningMap ρ σ) := by
  have : Nontrivial K := (algebraMap K L).domain_nontrivial
  rw [← (intertwiningMapBaseChangeEquivOfProjective ρ σ).finrank_eq, Module.finrank_baseChange]

end Projective

/-- **Intertwiners out of a projective lattice have the same dimension on every fibre.** For a
principal ideal domain `K`, representations `ρ` and `σ` of `G` on finitely generated `K`-modules
with `ρ` projective over `K[G]` and `σ` on a free module, and nonzero commutative `K`-algebras `A`
and `B`, the intertwiner spaces of the base changes to `A` and to `B` have the same rank. For `K`
a discrete valuation ring with residue field `k` and fraction field `F` this is
`dim_k Hom_G(k ⊗_K V, k ⊗_K W) = dim_F Hom_G(F ⊗_K V, F ⊗_K W)`. -/
theorem finrank_intertwiningMap_baseChange_eq_of_projective [IsDomain K] [IsPrincipalIdealRing K]
    [Module.Finite K V] [Module.Finite K W] [Module.Free K W] (A B : Type*) [CommRing A]
    [Nontrivial A] [Algebra K A] [CommRing B] [Nontrivial B] [Algebra K B]
    (ρ : Representation K G V) (σ : Representation K G W) [Module.Projective K[G] ρ.asModule] :
    Module.finrank A (IntertwiningMap (baseChange A ρ) (baseChange A σ)) =
      Module.finrank B (IntertwiningMap (baseChange B ρ) (baseChange B σ)) := by
  have : Module.Finite K[G] ρ.asModule := .of_restrictScalars_finite K _ _
  rw [finrank_intertwiningMap_baseChange_of_projective,
    finrank_intertwiningMap_baseChange_of_projective]

end Intertwiner

section Field

variable {K L G V W : Type*} [Field K] [CommRing L] [Nontrivial L] [Algebra K L] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Intertwiner dimensions are unchanged by scalar extension.** For representations of any
monoid over a field `K`, with source finitely generated over `K[G]`, and a nonzero commutative
`K`-algebra `L`, the intertwiner space of the base changes has the same dimension over `L` as the
original one over `K`. -/
theorem finrank_intertwiningMap_baseChange (ρ : Representation K G V)
    (σ : Representation K G W) [Module.Finite K[G] ρ.asModule] :
    Module.finrank L (IntertwiningMap (baseChange L ρ) (baseChange L σ)) =
      Module.finrank K (IntertwiningMap ρ σ) := by
  rw [← (intertwiningMapBaseChangeEquivOfFree ρ σ).finrank_eq, Module.finrank_baseChange]

end Field

section Character

variable {O G V W : Type*} [CommRing O] [Group G] [Fintype G] [AddCommGroup V] [Module O V]
  [Module.Free O V] [Module.Finite O V] [AddCommGroup W] [Module O W] [Module.Free O W]
  [Module.Finite O W]

/-- **The pairing of the characters of two lattices.** Let `ρ` and `σ` be representations of a
finite group `G` on finitely generated free modules over a commutative ring `O`, and let `K` be a
field containing `O`, for instance the fraction field of a domain `O`. Then
`∑_g χ_σ(g) χ_ρ(g⁻¹) = |G| dim_K Hom_G(K ⊗ ρ, K ⊗ σ)` in `O`. If `|G|` is zero in `O`, both sides
are zero. -/
theorem sum_character_mul_character_inv_eq_card_mul_finrank_baseChange (K : Type*) [Field K]
    [Algebra O K] [FaithfulSMul O K] (ρ : Representation O G V) (σ : Representation O G W) :
    ∑ g, σ.character g * ρ.character g⁻¹ =
      Nat.card G * Module.finrank K (IntertwiningMap (baseChange K ρ) (baseChange K σ)) := by
  apply FaithfulSMul.algebraMap_injective O K
  have h : ∑ g, (baseChange K σ).character g * (baseChange K ρ).character g⁻¹ =
      Nat.card G * Module.finrank K (IntertwiningMap (baseChange K ρ) (baseChange K σ)) := by
    by_cases hG : (Nat.card G : K) = 0
    · rw [sum_character_mul_character_inv_eq_zero_of_natCard_eq_zero _ _ hG, hG, zero_mul]
    · have : Invertible (Nat.card G : K) := invertibleOfNonzero hG
      rw [← card_inv_mul_sum_char_mul_char_eq_finrank, mul_inv_cancel_left₀ hG]
  simpa [character, LinearMap.trace_baseChange] using h

end Character

end Representation
