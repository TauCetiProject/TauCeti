/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.BoundedChain
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Spherical
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Iterated spherical affine Deligne–Lusztig loci of `GL_n` over Witt vectors

Let `k` be a commutative ring, `p` a prime, `σ = φ ^ r` a power of the Witt vector Frobenius,
`b ∈ GL_n(W(k)[1/p])`, and `μ₀, …, μ_{d-1} : Fin n → ℤ` cocharacters of the diagonal torus. The
*bounded chains* over a perfect `k`-algebra `S` of characteristic `p` are the chains
`Λ₀, Λ₁, …, Λ_d` of `W(S)`-lattices in `W(S)[1/p]ⁿ` such that the relative position of `Λ_i` and
`Λ_{i+1}` is at most `μ_i` at every perfect field point of `S`
(`TauCeti.AffineGrassmannian.wittBoundedChains`). The *iterated spherical locus* consists of the
bounded chains which are closed up by the Frobenius, `Λ_d = bσ(Λ₀)`. A lattice `Λ₀`
is a vector bundle `E₀` with a framing over `W(S)[1/p]`, and an iterated chain factors the
modification from `σ^* E₀` to `E₀` given by `b` into `d` modifications bounded by the `μ_i`.

The iterated locus is the fibre product of the bounded chains with the graph of `Λ ↦ bσ(Λ)`
(`TauCeti.ADLV.isPullback_wittIteratedSphericalLocus`). The first lattice of an iterated chain
defines a map to the bounded spherical locus `X_{≤ Σ μ_i}(b)`, when the `μ_i` are ordered the same
way, for example all dominant. For `d = 1` it is an isomorphism. Every perfect field point of
`X_{≤ Σ μ_i}(b)` is the first lattice of an iterated chain, for every order of the entries of the
`μ_i`. So the map is surjective on perfect field points when it is defined.

The iterated locus is stratified by the exact relative position `ν` of `Λ₀` and `bσ(Λ₀)`: the
stratum of the endpoint `ν` consists of the chains whose first lattice lies in `X_ν(b)`. Over a
perfect field these strata, for `ν` majorized by `Σ μ_i`, cover the iterated locus when the `μ_i`
are ordered the same way, and every point of `X_ν(b)` is the first lattice of a chain in the stratum
of `ν`.

## Main definitions

* `TauCeti.ADLV.wittIteratedSphericalLocus`: the iterated spherical locus.
* `TauCeti.ADLV.wittIteratedSphericalLocusToBounded`: the map `(Λ_i) ↦ Λ₀` to `X_{≤ Σ μ_i}(b)`.
* `TauCeti.ADLV.wittIteratedSphericalLocusStratum`: the stratum of an endpoint `ν` of the iterated
  locus.
* `TauCeti.ADLV.wittIteratedSphericalLocusStratumToSpherical`: its map `(Λ_i) ↦ Λ₀` to `X_ν(b)`.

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
* `TauCeti.ADLV.wittIteratedSphericalLocus_obj_field_eq_biUnion`: over a perfect field, the endpoint
  strata for `ν` majorized by `Σ μ_i` cover the iterated locus.
* `TauCeti.ADLV.surjective_wittIteratedSphericalLocusStratumToSpherical_app_field`: for `ν`
  majorized by `Σ μ_i`, the map from the stratum of `ν` to `X_ν(b)` is surjective on perfect field
  points.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory Limits Matrix TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n r d : ℕ}
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

local notation "𝕎" => WittVector p

variable {b : GL (Fin n) (Localization.Away (p : WittVector p k))} {μ μ' : Fin d → Fin n → ℤ}
  {ν : Fin n → ℤ}

variable (r b μ) in
/-- The *iterated spherical locus*: chains `Λ₀, …, Λ_d` of lattices with `Λ_d = bσ(Λ₀)` such that
`Λ_i` and `Λ_{i+1}` are in relative position at most `μ i` at every perfect field point. -/
noncomputable def wittIteratedSphericalLocus :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  Subfunctor.equalizer
    ((wittBoundedChains k μ).ι ≫ FunctorToTypes.pi.π _ 0 ≫ wittFrobeniusTwistHom r b)
    ((wittBoundedChains k μ).ι ≫ FunctorToTypes.pi.π _ (Fin.last d))

variable
  {Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.ADLV.wittIteratedSphericalLocus`. -/
@[simp↓]
theorem mem_wittIteratedSphericalLocus : Λ ∈ (wittIteratedSphericalLocus r b μ).obj S ↔
    (∀ i : Fin d, HasWittRelativePositionLE (μ i) (Λ i.castSucc) (Λ i.succ)) ∧
      wittFrobeniusTwist r (wittMapGL S.obj b) (Λ 0) = Λ (Fin.last d) := by
  rw [wittIteratedSphericalLocus, Subfunctor.equalizer_obj, Set.mem_ofPred_eq,
    ← mem_wittBoundedChains, ← exists_prop]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, wittFrobeniusTwistHom_app_apply,
    FunctorToTypes.pi.π_app_apply, Subfunctor.ι_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

/-- An iterated chain is a bounded chain. -/
theorem wittIteratedSphericalLocus_le_wittBoundedChains :
    wittIteratedSphericalLocus.{w} r b μ ≤ wittBoundedChains k μ :=
  Subfunctor.equalizer_le _ _

/-- Larger bounds on the steps give a larger iterated locus. -/
theorem wittIteratedSphericalLocus_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittIteratedSphericalLocus.{w} r b μ ≤ wittIteratedSphericalLocus r b μ' :=
  fun _ _ hΛ ↦
    have hΛ := mem_wittIteratedSphericalLocus.mp hΛ
    mem_wittIteratedSphericalLocus.mpr ⟨fun i ↦ (hΛ.1 i).mono (h i), hΛ.2⟩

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

/-- The inclusion of the iterated spherical locus into the product of affine Grassmannians is a
fieldwise embedding: whether a tuple of lattices over a perfect field is an iterated chain can be
tested over any perfect extension field. -/
theorem isFieldwiseEmbedding_wittIteratedSphericalLocus_ι
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin d → Fin n → ℤ) :
    IsFieldwiseEmbedding (wittIteratedSphericalLocus.{w, u} r b μ).ι :=
  isFieldwiseEmbedding_ι_of_exists_ideal fun Λ ↦ by
    obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittIteratedSphericalLocus_iff r b μ Λ
    exact ⟨I, ⊤, fun φ ↦ by rw [hI φ, Ideal.map_top, and_iff_left rfl]⟩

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
  exact (Eq.congr_left (wittFrobeniusTwist_mul_mul_inv_smul r _ _ _ _)).trans
    (smul_left_cancel_iff _)

/-- The first lattice of an iterated chain lies in the bounded spherical locus for the sum of the
bounds, when the bounds are ordered the same way. -/
theorem apply_zero_mem_wittBoundedSphericalLocus
    (hΛ : Λ ∈ (wittIteratedSphericalLocus r b μ).obj S)
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    Λ 0 ∈ (wittBoundedSphericalLocus r b (∑ i, μ i)).obj S := by
  obtain ⟨hchain, hlast⟩ := mem_wittIteratedSphericalLocus.mp hΛ
  rw [mem_wittBoundedSphericalLocus, hlast]
  exact hasWittRelativePositionLE_of_chain hchain hμ

variable (r b) in
/-- The map from the iterated spherical locus to the bounded spherical locus `X_{≤ Σ μ_i}(b)`, which
sends a chain `Λ₀, …, Λ_d` to `Λ₀`. The bounds `μ_i` are ordered the same way. -/
noncomputable def wittIteratedSphericalLocusToBounded
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    (wittIteratedSphericalLocus.{w, u} r b μ).toFunctor ⟶
      (wittBoundedSphericalLocus r b (∑ i, μ i)).toFunctor :=
  Subfunctor.lift ((wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0) <| by
    rintro S _ ⟨Λ, rfl⟩
    simpa using apply_zero_mem_wittBoundedSphericalLocus Λ.property hμ

/-- The map to `X_{≤ Σ μ_i}(b)` followed by the inclusion into the affine Grassmannian is the
projection to the first lattice. -/
@[reassoc (attr := simp)]
theorem wittIteratedSphericalLocusToBounded_comp_ι
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    wittIteratedSphericalLocusToBounded.{w} r b hμ ≫ Subfunctor.ι _ =
      (wittIteratedSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0 :=
  Subfunctor.lift_ι _ _

/-- The map to `X_{≤ Σ μ_i}(b)` sends a chain to its first lattice. The lemma is tagged `simp↓`
because `simp` otherwise first rewrites the type of the chain, and then the lemma does not apply. -/
@[simp↓]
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
      mem_wittIteratedSphericalLocus.mpr ⟨fun i ↦ ?_, by simp⟩⟩,
      Subtype.ext ((coe_wittIteratedSphericalLocusToBounded_app hμ _).trans
        (by simp))⟩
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
  have : Mono (FunctorToTypes.prod.lift (𝟙 _) (wittFrobeniusTwistHom.{w, u} r b)) :=
    mono_of_mono_fac (FunctorToTypes.prod.lift_fst _ _)
  -- By definition of `FunctorToTypes.prod.lift`, `FunctorToTypes.pi.π` and `Subfunctor.homOfLe`,
  -- both maps to the product send a chain or a lattice to a pair of its values.
  refine (NatTrans.isPullback_of_preimage_range _ _ _ _ ?_ ?_).flip
  · refine NatTrans.ext (funext fun S ↦ ?_)
    apply ConcreteCategory.hom_ext
    exact fun Λ ↦ Prod.ext rfl
      ((wittFrobeniusTwistHom_app_apply _).trans (mem_wittIteratedSphericalLocus.mp Λ.property).2)
  · rw [Subfunctor.range_homOfLe]
    ext S Λ
    rw [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.range_obj, Set.mem_range,
      Subfunctor.preimage_obj, Set.mem_preimage, mem_wittIteratedSphericalLocus]
    refine Iff.trans ⟨fun ⟨Λ₀, h⟩ ↦ ?_, fun h ↦ ⟨Λ.val 0, Prod.ext rfl
      ((wittFrobeniusTwistHom_app_apply _).trans h)⟩⟩
        (and_iff_right (mem_wittBoundedChains.mp Λ.property)).symm
    obtain rfl : Λ₀ = Λ.val 0 := congrArg Prod.fst h
    exact (wittFrobeniusTwistHom_app_apply _).symm.trans (congrArg Prod.snd h)

/-! ### Endpoint strata -/

variable (r b μ ν) in
/-- The *stratum of the endpoint `ν`* of the iterated spherical locus: the iterated chains
`Λ₀, …, Λ_d` whose first lattice lies in `X_ν(b)`, that is, `Λ₀` and `Λ_d = bσ(Λ₀)` are in relative
position exactly `ν` at every perfect field point. -/
noncomputable def wittIteratedSphericalLocusStratum :
    Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittIteratedSphericalLocus r b μ ⊓
    (wittSphericalLocus r b ν).preimage (FunctorToTypes.pi.π _ 0)

/-- Unfolds `TauCeti.ADLV.wittIteratedSphericalLocusStratum`. -/
@[simp↓]
theorem mem_wittIteratedSphericalLocusStratum :
    Λ ∈ (wittIteratedSphericalLocusStratum r b μ ν).obj S ↔
      Λ ∈ (wittIteratedSphericalLocus r b μ).obj S ∧ Λ 0 ∈ (wittSphericalLocus r b ν).obj S :=
  Iff.rfl

/-- Each endpoint stratum is contained in the iterated spherical locus. -/
theorem wittIteratedSphericalLocusStratum_le :
    wittIteratedSphericalLocusStratum.{w} r b μ ν ≤ wittIteratedSphericalLocus r b μ :=
  inf_le_left

/-- Each endpoint stratum is monotone in the bounds `μ_i` of the steps. -/
theorem wittIteratedSphericalLocusStratum_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittIteratedSphericalLocusStratum.{w} r b μ ν ≤ wittIteratedSphericalLocusStratum r b μ' ν :=
  inf_le_inf_right _ (wittIteratedSphericalLocus_mono h)

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates each endpoint stratum by `h`. -/
theorem preimage_wittIteratedSphericalLocusStratum_twistedConj
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittIteratedSphericalLocusStratum.{w} r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ
        ν).preimage (FunctorToTypes.piMap fun _ ↦ wittTranslateHom h) =
      wittIteratedSphericalLocusStratum r b μ ν := by
  ext S Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittIteratedSphericalLocusStratum,
    mem_wittIteratedSphericalLocusStratum]
  refine and_congr ?_ ?_
  · rw [← preimage_wittIteratedSphericalLocus_twistedConj (b := b) h, Subfunctor.preimage_obj,
      Set.mem_preimage]
  · rw [FunctorToTypes.piMap_app_apply, wittTranslateHom_app_apply,
      smul_mem_wittSphericalLocus_twistedConj_iff]

/-- The stratum of an endpoint only depends on `ν` up to permutation. -/
@[simp]
theorem wittIteratedSphericalLocusStratum_comp_perm (σ : Equiv.Perm (Fin n)) :
    wittIteratedSphericalLocusStratum.{w} r b μ (ν ∘ σ) =
      wittIteratedSphericalLocusStratum r b μ ν := by
  rw [wittIteratedSphericalLocusStratum, wittIteratedSphericalLocusStratum,
    wittSphericalLocus_comp_perm]

/-- The inclusion of an endpoint stratum into the product of affine Grassmannians is a fieldwise
embedding. -/
theorem isFieldwiseEmbedding_wittIteratedSphericalLocusStratum_ι
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin d → Fin n → ℤ) (ν : Fin n → ℤ) :
    IsFieldwiseEmbedding (wittIteratedSphericalLocusStratum.{w, u} r b μ ν).ι :=
  (isFieldwiseEmbedding_wittIteratedSphericalLocus_ι b μ).inf
    ((isFieldwiseEmbedding_wittSphericalLocus_ι b ν).preimage _)

variable (r b μ ν) in
/-- The map from the stratum of the endpoint `ν` to `X_ν(b)`, which sends a chain `Λ₀, …, Λ_d` to
`Λ₀`. -/
noncomputable def wittIteratedSphericalLocusStratumToSpherical :
    (wittIteratedSphericalLocusStratum.{w, u} r b μ ν).toFunctor ⟶
      (wittSphericalLocus r b ν).toFunctor :=
  Subfunctor.lift ((wittIteratedSphericalLocusStratum r b μ ν).ι ≫ FunctorToTypes.pi.π _ 0) <| by
    rintro S _ ⟨Λ, rfl⟩
    simpa using (mem_wittIteratedSphericalLocusStratum.mp Λ.property).2

/-- The map from an endpoint stratum to `X_ν(b)` followed by the inclusion into the affine
Grassmannian is the projection to the first lattice. -/
@[reassoc (attr := simp)]
theorem wittIteratedSphericalLocusStratumToSpherical_comp_ι :
    wittIteratedSphericalLocusStratumToSpherical.{w} r b μ ν ≫ Subfunctor.ι _ =
      (wittIteratedSphericalLocusStratum r b μ ν).ι ≫ FunctorToTypes.pi.π _ 0 :=
  Subfunctor.lift_ι _ _

/-- The map from an endpoint stratum to `X_ν(b)` sends a chain to its first lattice. -/
@[simp↓]
theorem coe_wittIteratedSphericalLocusStratumToSpherical_app
    (Λ : (wittIteratedSphericalLocusStratum r b μ ν).toFunctor.obj S) :
    ((wittIteratedSphericalLocusStratumToSpherical r b μ ν).app S Λ).val = Λ.val 0 :=
  (rfl)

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

/-- **Every point of `X_ν(b)` over a perfect field lifts to the stratum of `ν`**, for `ν` majorized
by `Σ μ_i`: the map from the stratum of `ν` to `X_ν(b)` is surjective on perfect field points. The
entries of the `μ_i` need not be ordered the same way. -/
theorem surjective_wittIteratedSphericalLocusStratumToSpherical_app_field
    (hν : Majorizes ν (∑ i, μ i)) :
    Function.Surjective ((wittIteratedSphericalLocusStratumToSpherical r b μ ν).app
      ⟨CommAlgCat.of k K, hK⟩) := fun Λ ↦
  let ⟨Γ, hΓ, h₀⟩ := exists_mem_wittIteratedSphericalLocus_field
    (wittBoundedSphericalLocus_mono hν _
      (wittSphericalLocus_le_wittBoundedSphericalLocus _ Λ.property))
  ⟨⟨Γ, mem_wittIteratedSphericalLocusStratum.mpr ⟨hΓ, h₀ ▸ Λ.property⟩⟩, Subtype.ext h₀⟩

/-- **An endpoint stratum is nonempty when its affine Deligne–Lusztig variety is.** For `ν`
majorized by `Σ μ_i`, the stratum of the endpoint `ν` has a point over a perfect field exactly when
`X_ν(b)` has one. This includes the top endpoint `ν = Σ μ_i`. The entries of the `μ_i` need not be
ordered the same way. -/
theorem nonempty_wittIteratedSphericalLocusStratum_field_iff (hν : Majorizes ν (∑ i, μ i)) :
    ((wittIteratedSphericalLocusStratum r b μ ν).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty ↔
      ((wittSphericalLocus r b ν).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty :=
  ⟨fun ⟨_, hΓ⟩ ↦ ⟨_, (mem_wittIteratedSphericalLocusStratum.mp hΓ).2⟩, fun ⟨Λ, hΛ⟩ ↦
    let ⟨Γ, _⟩ := surjective_wittIteratedSphericalLocusStratumToSpherical_app_field hν ⟨Λ, hΛ⟩
    ⟨Γ.val, Γ.property⟩⟩

/-- **The endpoint strata cover the iterated locus.** On a perfect field point, when the bounds are
ordered the same way, the iterated spherical locus is the union of the strata of the endpoints `ν`
majorized by `Σ μ_i`. -/
theorem wittIteratedSphericalLocus_obj_field_eq_biUnion
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    (wittIteratedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ =
      ⋃ (ν : Fin n → ℤ) (_ : Majorizes ν (∑ i, μ i)),
        (wittIteratedSphericalLocusStratum r b μ ν).obj ⟨CommAlgCat.of k K, hK⟩ := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hK.natCast_eq_zero
  have : PerfectRing K p := hK.perfectRing
  refine Set.ext fun Γ ↦ ⟨fun hΓ ↦ ?_, fun hΓ ↦ ?_⟩
  · have h := apply_zero_mem_wittBoundedSphericalLocus hΓ hμ
    rw [wittBoundedSphericalLocus_obj_field_eq_biUnion] at h
    simp only [Set.mem_iUnion, exists_prop] at h ⊢
    obtain ⟨ν, hν, h⟩ := h
    exact ⟨ν, hν, mem_wittIteratedSphericalLocusStratum.mpr ⟨hΓ, h⟩⟩
  · simp only [Set.mem_iUnion, exists_prop] at hΓ
    obtain ⟨ν, -, hΓ⟩ := hΓ
    exact wittIteratedSphericalLocusStratum_le _ hΓ

end Field

end TauCeti.ADLV
