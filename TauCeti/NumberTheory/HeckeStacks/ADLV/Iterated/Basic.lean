/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Iterated spherical affine Deligne–Lusztig loci of `GL_n` over Witt vectors

Let `k` be a commutative ring, `p` a prime, `σ = φ ^ r` a power of the Witt vector Frobenius,
`b ∈ GL_n(W(k)[1/p])`, and `μ₀, …, μ_{d-1} : Fin n → ℤ` cocharacters of the diagonal torus. The
*bounded chains* over a perfect `k`-algebra `S` of characteristic `p` are the chains
`Λ₀, Λ₁, …, Λ_d` of `W(S)`-lattices in `W(S)[1/p]ⁿ` such that the relative position of `Λ_i` and
`Λ_{i+1}` is at most `μ_i` at every perfect field point of `S`. The *iterated spherical locus*
consists of the bounded chains which are closed up by the Frobenius, `Λ_d = bσ(Λ₀)`. A lattice `Λ₀`
is a vector bundle `E₀` with a framing over `W(S)[1/p]`, and an iterated chain factors the
modification from `σ^* E₀` to `E₀` given by `b` into `d` modifications bounded by the `μ_i`.

The iterated locus is the fibre product of the bounded chains with the graph of `Λ ↦ bσ(Λ)`
(`TauCeti.ADLV.isPullback_wittIteratedSphericalLocus`). The first lattice of an iterated chain
defines a map to the bounded spherical locus `X_{≤ Σ μ_i}(b)`, when the `μ_i` are ordered the same
way, for example all dominant. For `d = 1` it is an isomorphism. Every perfect field point of
`X_{≤ Σ μ_i}(b)` is the first lattice of an iterated chain, for every order of the entries of the
`μ_i`. So the map is surjective on perfect field points when it is defined.

## Main definitions

* `TauCeti.ADLV.wittBoundedChains`: the functor of bounded chains of lattices.
* `TauCeti.ADLV.wittIteratedSphericalLocus`: the iterated spherical locus.
* `TauCeti.ADLV.wittIteratedSphericalLocusToBounded`: the map `(Λ_i) ↦ Λ₀` to `X_{≤ Σ μ_i}(b)`.

## Main results

* `TauCeti.ADLV.isPullback_wittIteratedSphericalLocus`: the endpoint square.
* `TauCeti.ADLV.isIso_wittIteratedSphericalLocusToBounded_of_one`: for one step, the map to
  `X_{≤μ₀}(b)` is an isomorphism.
* `TauCeti.ADLV.exists_ideal_map_mem_wittIteratedSphericalLocus_iff`: the iterated locus is closed
  in the product of affine Grassmannians.
* `TauCeti.ADLV.preimage_wittIteratedSphericalLocus_twistedConj`: changing `b` within its
  `σ`-conjugacy class translates the iterated loci.
* `TauCeti.ADLV.exists_mem_wittIteratedSphericalLocus_field`: on perfect field points, every lattice
  in `X_{≤ Σ μ_i}(b)` is the first lattice of an iterated chain.
* `TauCeti.ADLV.nonempty_wittIteratedSphericalLocus_field_iff`: when the bounds are ordered the same
  way, the iterated locus has a point over a perfect field exactly when `X_{≤ Σ μ_i}(b)` has one.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory Limits Matrix

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n r d : ℕ}
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

local notation "𝕎" => WittVector p

section Chains

variable (k) in
/-- The functor of *bounded chains* of lattices: chains `Λ₀, …, Λ_d` such that `Λ_i` and `Λ_{i+1}`
are in relative position at most `μ i` at every perfect field point. -/
noncomputable def wittBoundedChains (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ)}
  map {S T} f Λ hΛ i := by
    rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePositionLE.awayNatCastBaseChange (hΛ i) _

variable {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.ADLV.wittBoundedChains`. -/
@[simp↓]
theorem mem_wittBoundedChains : Λ ∈ (wittBoundedChains k μ).obj S ↔
    ∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ) :=
  Iff.rfl

/-- Larger bounds on the steps allow more chains. -/
theorem wittBoundedChains_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittBoundedChains.{w} (p := p) k μ ≤ wittBoundedChains k μ' :=
  fun _ _ hΛ i ↦ (hΛ i).mono (h i)

/-- The end points of a bounded chain are in relative position at most `∑ i, μ i`, when the bounds
are ordered the same way. -/
theorem hasWittRelativePositionLE_of_mem_wittBoundedChains
    (hΛ : Λ ∈ (wittBoundedChains k μ).obj S) (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    HasWittRelativePositionLE (∑ i, μ i) (Λ 0) (Λ (Fin.last d)) :=
  hasWittRelativePositionLE_of_chain hΛ hμ

/-- The bounded chains are closed in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittBoundedChains_iff (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈ (wittBoundedChains k μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  choose I hI using fun i ↦
    exists_ideal_hasWittRelativePositionLE_iff (μ i) (Λ i.castSucc) (Λ i.succ)
  refine ⟨⨆ i, I i, fun {T} f ↦ ?_⟩
  rw [iSup_le_iff, mem_wittBoundedChains]
  refine forall_congr' fun i ↦ ?_
  rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hI i T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj)

end Chains

variable {b : GL (Fin n) (Localization.Away (p : WittVector p k))} {μ μ' : Fin d → Fin n → ℤ}

variable (r b μ) in
/-- The *iterated spherical locus*: chains `Λ₀, …, Λ_d` of lattices with `Λ_d = bσ(Λ₀)` such that
`Λ_i` and `Λ_{i+1}` are in relative position at most `μ i` at every perfect field point. -/
noncomputable def wittIteratedSphericalLocus :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | Λ ∈ (wittBoundedChains k μ).obj S ∧
    wittFrobeniusTwist r (wittMapGL S.obj b) (Λ 0) = Λ (Fin.last d)}
  map f Λ hΛ := ⟨(wittBoundedChains k μ).map f hΛ.1,
    (map_wittFrobeniusTwist f (Λ 0)).symm.trans
      (congrArg ((perfectAlgebraWittLatticeFunctor p n k).map f) hΛ.2)⟩

variable
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.ADLV.wittIteratedSphericalLocus`. -/
@[simp↓]
theorem mem_wittIteratedSphericalLocus : Λ ∈ (wittIteratedSphericalLocus r b μ).obj S ↔
    (∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ)) ∧
      wittFrobeniusTwist r (wittMapGL S.obj b) (Λ 0) = Λ (Fin.last d) :=
  Iff.rfl

/-- An iterated chain is a bounded chain. -/
theorem wittIteratedSphericalLocus_le_wittBoundedChains :
    wittIteratedSphericalLocus.{w} r b μ ≤ wittBoundedChains k μ :=
  fun _ _ hΛ ↦ hΛ.1

/-- Larger bounds on the steps give a larger iterated locus. -/
theorem wittIteratedSphericalLocus_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittIteratedSphericalLocus.{w} r b μ ≤ wittIteratedSphericalLocus r b μ' :=
  fun S _ hΛ ↦ ⟨wittBoundedChains_mono h S hΛ.1, hΛ.2⟩

/-- The iterated spherical locus is closed in the product of affine Grassmannians: for each tuple
`Λ` over `S` there is an ideal `I` of `S` such that the base change of `Λ` along `f : S → T` is an
iterated chain if and only if `f` kills `I`. -/
theorem exists_ideal_map_mem_wittIteratedSphericalLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
            (wittIteratedSphericalLocus r b μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittBoundedChains_iff μ Λ
  -- Equality of lattices over a perfect ring is relative position at most zero.
  obtain ⟨J, hJ⟩ := exists_ideal_hasWittRelativePositionLE_iff 0
    (wittFrobeniusTwist r (wittMapGL S.obj b) (Λ 0)) (Λ (Fin.last d))
  refine ⟨I ⊔ J, fun {T} f ↦ ?_⟩
  have := T.property.perfectRing
  rw [sup_le_iff, ← hI, ← hJ T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj),
    hasWittRelativePositionLE_zero_iff T.property.natCast_eq_zero]
  simp only [mem_wittIteratedSphericalLocus, mem_wittBoundedChains, FunctorToTypes.pi_map_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, awayNatCastBaseChange_wittFrobeniusTwist,
    map_wittMapGL]

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates the iterated spherical locus by
`h`. -/
theorem preimage_wittIteratedSphericalLocus_twistedConj
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittIteratedSphericalLocus.{w} r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).preimage
        (FunctorToTypes.piMap fun _ ↦ wittTranslateHom h) =
      wittIteratedSphericalLocus r b μ := by
  ext S Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittIteratedSphericalLocus,
    mem_wittIteratedSphericalLocus, map_mul, map_mul, map_inv, wittMapGL_wittFrobeniusGL]
  simp only [FunctorToTypes.piMap_app_apply, wittTranslateHom_app_apply]
  refine and_congr (forall_congr' fun i ↦ hasWittRelativePositionLE_smul_iff _) ?_
  exact (Eq.congr_left (wittFrobeniusTwist_twistedConj_smul r _ _ _ _)).trans
    (smul_left_cancel_iff _)

/-- The first lattice of an iterated chain lies in the bounded spherical locus for the sum of the
bounds, when the bounds are ordered the same way. -/
theorem apply_zero_mem_wittBoundedSphericalLocus
    (hΛ : Λ ∈ (wittIteratedSphericalLocus r b μ).obj S)
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    Λ 0 ∈ (wittBoundedSphericalLocus r b (∑ i, μ i)).obj S := by
  rw [mem_wittBoundedSphericalLocus, (mem_wittIteratedSphericalLocus.mp hΛ).2]
  exact hasWittRelativePositionLE_of_mem_wittBoundedChains hΛ.1 hμ

variable (r b) in
/-- The map from the iterated spherical locus to the bounded spherical locus `X_{≤ Σ μ_i}(b)`, which
sends a chain `Λ₀, …, Λ_d` to `Λ₀`. The bounds `μ_i` are ordered the same way. -/
noncomputable def wittIteratedSphericalLocusToBounded
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    (wittIteratedSphericalLocus.{w, u} r b μ).toFunctor ⟶
      (wittBoundedSphericalLocus r b (∑ i, μ i)).toFunctor :=
  Subfunctor.lift ((wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0) <| by
    rintro S _ ⟨Λ, rfl⟩
    exact apply_zero_mem_wittBoundedSphericalLocus Λ.property hμ

/-- The map to `X_{≤ Σ μ_i}(b)` followed by the inclusion into the affine Grassmannian is the
projection to the first lattice. -/
@[reassoc (attr := simp)]
theorem wittIteratedSphericalLocusToBounded_comp_ι
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    wittIteratedSphericalLocusToBounded.{w} r b hμ ≫ Subfunctor.ι _ =
      (wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0 :=
  Subfunctor.lift_ι _ _

/-- The map to `X_{≤ Σ μ_i}(b)` sends a chain to its first lattice. -/
theorem coe_wittIteratedSphericalLocusToBounded_app
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j))
    (Λ : (wittIteratedSphericalLocus r b μ).toFunctor.obj S) :
    ((wittIteratedSphericalLocusToBounded r b hμ).app S Λ).val = Λ.val 0 :=
  (rfl)

/-- For one step, the map from the iterated spherical locus to the bounded spherical locus is an
isomorphism: the chain `Λ₀, bσ(Λ₀)` is determined by its first lattice. -/
theorem isIso_wittIteratedSphericalLocusToBounded_of_one {μ : Fin 1 → Fin n → ℤ}
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    IsIso (wittIteratedSphericalLocusToBounded.{w} r b hμ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun S ↦ (isIso_iff_bijective _).mpr
    ⟨fun Λ Λ' h ↦ Subtype.ext (funext fun i ↦ ?_), fun Λ ↦ ?_⟩
  · have h₀ : Λ.val 0 = Λ'.val 0 := by
      rw [← coe_wittIteratedSphericalLocusToBounded_app hμ, h,
        coe_wittIteratedSphericalLocusToBounded_app]
    induction i using Fin.lastCases with
    | last =>
      rw [← (mem_wittIteratedSphericalLocus.mp Λ.property).2, h₀,
        (mem_wittIteratedSphericalLocus.mp Λ'.property).2]
    | cast i => rwa [Subsingleton.elim i 0]
  · have hΛ := mem_wittBoundedSphericalLocus.mp Λ.property
    refine ⟨⟨![Λ.val, wittFrobeniusTwist r (wittMapGL S.obj b) Λ.val],
      mem_wittIteratedSphericalLocus.mpr ⟨fun i ↦ ?_, rfl⟩⟩, Subtype.ext rfl⟩
    rw [Subsingleton.elim i 0]
    simpa using hΛ

variable (r b μ) in
/-- **The endpoint square.** The iterated spherical locus is the fibre product of the bounded
chains with the graph of the Frobenius twist `Λ ↦ bσ(Λ)`, over the end points `(Λ₀, Λ_d)`. -/
theorem isPullback_wittIteratedSphericalLocus :
    IsPullback (Subfunctor.homOfLe (wittIteratedSphericalLocus_le_wittBoundedChains.{w, u}
        (r := r) (b := b) (μ := μ)))
      ((wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0)
      (FunctorToTypes.prod.lift ((wittBoundedChains k μ).ι ≫ FunctorToTypes.pi.π _ 0)
        ((wittBoundedChains k μ).ι ≫ FunctorToTypes.pi.π _ (Fin.last d)))
      (FunctorToTypes.prod.lift (𝟙 _) (wittFrobeniusTwistHom r b)) := by
  refine IsPullback.of_forall_isPullback_app fun S ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, fun Λ Λ' h ↦ ?_, fun Λ Λ₀ h ↦ ?_⟩
  -- The components of the maps to the product are the pairs of values, by definition of
  -- `FunctorToTypes.prod.lift`.
  · apply ConcreteCategory.hom_ext
    exact fun Λ ↦ Prod.ext rfl
      ((mem_wittIteratedSphericalLocus.mp Λ.property).2.symm.trans
        (wittFrobeniusTwistHom_app_apply _).symm)
  · have h₁ := h.1
    simp only [Subfunctor.homOfLe_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at h₁
    exact Subtype.ext (Subtype.mk.inj h₁)
  · have h₀ : Λ.val 0 = Λ₀ := congrArg Prod.fst h
    have h₁ : Λ.val (Fin.last d) = wittFrobeniusTwist r (wittMapGL S.obj b) Λ₀ :=
      (congrArg Prod.snd h).trans (wittFrobeniusTwistHom_app_apply Λ₀)
    exact ⟨⟨Λ.val, mem_wittIteratedSphericalLocus.mpr ⟨mem_wittBoundedChains.mp Λ.property, by
      rw [h₀, h₁]⟩⟩, rfl, h₀⟩

section Field

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- **Iterated chains over a perfect field.** Every lattice in `X_{≤ Σ μ_i}(b)` over a perfect field
is the first lattice of an iterated chain with bounds `μ_i`. The entries of the `μ_i` need not be
ordered the same way. -/
theorem exists_mem_wittIteratedSphericalLocus_field
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittBoundedSphericalLocus r b (∑ i, μ i)).obj ⟨CommAlgCat.of k K, hK⟩) :
    ∃ Γ ∈ (wittIteratedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩, Γ 0 = Λ := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hK.natCast_eq_zero
  have : PerfectRing K p := hK.perfectRing
  obtain ⟨Γ, h₀, h₁, hΓ⟩ :=
    (mem_wittBoundedSphericalLocus_field_iff.mp hΛ).exists_chain
  refine ⟨Γ, mem_wittIteratedSphericalLocus.mpr ⟨fun i ↦ ?_, ?_⟩, h₀⟩
  · exact (hasWittRelativePositionLE_iff_hasRelativePositionLE (K := K)).mpr (hΓ i)
  · rw [h₀, h₁]

/-- The iterated spherical locus has a point over a perfect field exactly when the bounded
spherical locus `X_{≤ Σ μ_i}(b)` has one, when the bounds are ordered the same way. -/
theorem nonempty_wittIteratedSphericalLocus_field_iff
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    ((wittIteratedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty ↔
      ((wittBoundedSphericalLocus r b (∑ i, μ i)).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty :=
  ⟨fun ⟨_, hΛ⟩ ↦ ⟨_, apply_zero_mem_wittBoundedSphericalLocus hΛ hμ⟩, fun ⟨_, hΛ⟩ ↦
    let ⟨Γ, hΓ, _⟩ := exists_mem_wittIteratedSphericalLocus_field hΛ
    ⟨Γ, hΓ⟩⟩

end Field

end TauCeti.ADLV
