/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Degree
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.SemiInfinite
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Minors
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Semi-infinite strata of the Witt vector affine Grassmannian

Let `p` be a prime. For `a : Fin n → ℤ` this file defines two subfunctors of the functor of Witt
vector lattices of `GL_n` (`TauCeti.AffineGrassmannian.wittLatticeFunctor`): the *semi-infinite
stratum* `S_a`, whose points over a perfect field `K` are the lattices `u diag(p^a) W(K)ⁿ` for upper
unitriangular matrices `u` over `W(K)[1/p]`, and the union `S_{≤a}` of the `S_b` for `b ≤ a` in the
dominance order. The strata are the orbits of the loop group of the unipotent radical `U` of the
Borel subgroup of upper triangular matrices.

The subfunctor `S_{≤a}` is closed and `S_a` is open in it. Indeed, over a perfect field `S_{≤a}` is
the locus of lattices of degree `∑ i, a i` whose minors on every upper set `s` of coordinates are
divisible by `p ^ ∑ i ∈ s, a i`
(`TauCeti.ProjectiveLattice.hasSemiInfinitePositionLE_iff_forall_minorSpan_le`). The degree is
locally constant, and a bound on the module of minors is a closed condition
(`TauCeti.AffineGrassmannian.exists_ideal_minorSpan_le_iff`).

Over a perfect ring `A` membership in `S_a` can be tested without passing to fields: the points of
`S_a` over `A` are exactly the lattices `u diag(p^a) W(A)ⁿ` for `u` over `W(A)[1/p]`.

## Main definitions

* `TauCeti.AffineGrassmannian.semiInfiniteWittLatticeSubfunctor p a`: the stratum `S_a`.
* `TauCeti.AffineGrassmannian.semiInfiniteLEWittLatticeSubfunctor p a`: the closed union `S_{≤a}`.

## Main results

* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_semiInfiniteLEWittLatticeSubfunctor_iff`: the
  subfunctor `S_{≤a}` is closed.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_semiInfiniteWittLatticeSubfunctor_iff`: the
  stratum `S_a` is open in `S_{≤a}`.
* `TauCeti.AffineGrassmannian.exists_isLocallyClosed_hasSemiInfinitePosition_iff`: the points of
  `Spec A` at which a lattice has semi-infinite position `a` form a locally closed set.
* `TauCeti.AffineGrassmannian.mem_semiInfiniteWittLatticeSubfunctor_iff_hasSemiInfinitePosition`:
  the points of `S_a` over a perfect ring as an orbit.
* `TauCeti.AffineGrassmannian.eq_of_mem_semiInfiniteWittLatticeSubfunctor`,
  `TauCeti.AffineGrassmannian.existsUnique_mem_semiInfiniteWittLatticeSubfunctor`: the strata are
  disjoint, and they exhaust the points over fields.
* `TauCeti.AffineGrassmannian.mem_semiInfiniteLEWittLatticeSubfunctor_iff_exists_mem`: over a field,
  `S_{≤a}` is the union of the `S_b` for `b ≤ a`.
* `exists_mem_semiInfiniteWittLatticeSubfunctor_hasWittRelativePositionLE_iff`:
  the stratum `S_a` meets the Schubert variety of `μ` exactly when `a` is majorized by `μ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VI.3, where the strata are treated for a general reductive group over the
  Beilinson–Drinfeld Grassmannian, and closedness is proved with lengths of quotients of lattices.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), §2.2.
* I. Mirković and K. Vilonen, *Geometric Langlands duality and representations of algebraic groups
  over commutative rings*, Ann. of Math. 166 (2007), §3.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### The strata as subfunctors -/

section Functor

variable {n : ℕ} {a b : Fin n → ℤ} {A : (isReducedFpAlgebra.{u} p).FullSubcategory}
  {Λ : (wittLatticeFunctor p n).obj A}

variable (p) in
/-- **The semi-infinite stratum `S_a` of the Witt vector lattice functor.** For `a : Fin n → ℤ`, the
subfunctor of lattices `Λ` whose base change to `W(K)`, for every ring map from `A` to a perfect
field `K` of characteristic `p`, is `u diag(p^a) W(K)ⁿ` for an upper unitriangular matrix `u` over
`W(K)[1/p]` (`TauCeti.ProjectiveLattice.HasSemiInfinitePosition`). -/
noncomputable def semiInfiniteWittLatticeSubfunctor (a : Fin n → ℤ) :
    Subfunctor (wittLatticeFunctor.{u} p n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
    HasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
      (Λ.awayNatCastBaseChange (WittVector.map φ))}
  map f Λ hΛ K _ _ _ φ := by
    rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact hΛ (φ.comp f.hom.hom)

variable (p) in
/-- **The closed union `S_{≤a}` of semi-infinite strata.** The subfunctor of lattices whose base
change to `W(K)`, for every ring map from `A` to a perfect field `K` of characteristic `p`, has
semi-infinite position at most `a` in the dominance order
(`TauCeti.ProjectiveLattice.HasSemiInfinitePositionLE`). -/
noncomputable def semiInfiniteLEWittLatticeSubfunctor (a : Fin n → ℤ) :
    Subfunctor (wittLatticeFunctor.{u} p n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
    HasSemiInfinitePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
      (Λ.awayNatCastBaseChange (WittVector.map φ))}
  map f Λ hΛ K _ _ _ φ := by
    rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact hΛ (φ.comp f.hom.hom)

/-- A lattice lies in `S_a` exactly when its base change to every perfect field has semi-infinite
position `a`. -/
@[simp]
theorem mem_semiInfiniteWittLatticeSubfunctor :
    Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        HasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
          (Λ.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- A lattice lies in `S_{≤a}` exactly when its base change to every perfect field has semi-infinite
position at most `a`. -/
@[simp]
theorem mem_semiInfiniteLEWittLatticeSubfunctor :
    Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        HasSemiInfinitePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
          (Λ.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- The stratum `S_a` is contained in `S_{≤a}`. -/
theorem semiInfiniteWittLatticeSubfunctor_le (a : Fin n → ℤ) :
    semiInfiniteWittLatticeSubfunctor.{u} p a ≤ semiInfiniteLEWittLatticeSubfunctor p a :=
  fun _ _ hΛ _ _ _ _ φ ↦ (hΛ φ).hasSemiInfinitePositionLE

/-- The subfunctors `S_{≤a}` are monotone in `a` for the dominance order. -/
theorem semiInfiniteLEWittLatticeSubfunctor_mono (hab : Dominates a b) :
    semiInfiniteLEWittLatticeSubfunctor.{u} p a ≤ semiInfiniteLEWittLatticeSubfunctor p b :=
  fun _ _ hΛ _ _ _ _ φ ↦ (hΛ φ).mono hab

/-- The lattices in `S_{≤a}` have constant degree `∑ i, a i`. -/
theorem semiInfiniteLEWittLatticeSubfunctor_le_wittDegreeSubfunctor (a : Fin n → ℤ) :
    semiInfiniteLEWittLatticeSubfunctor.{u} p a ≤ wittDegreeSubfunctor p n (∑ i, a i) :=
  fun _ _ hΛ ↦ mem_wittDegreeSubfunctor_iff_forall_perfectField.mpr fun _ _ _ _ φ ↦
    ((hasSemiInfinitePositionLE_iff_forall_minorSpan_le (WittVector.irreducible p)).mp (hΛ φ)).1

/-- The lattice `diag(p^a) W(A)ⁿ` lies in `S_a`. -/
theorem diagonal_mem_semiInfiniteWittLatticeSubfunctor (a : Fin n → ℤ)
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    diagonal a hξ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A :=
  fun _ _ _ _ _ ↦ (hasSemiInfinitePosition_diagonal hξ a).awayNatCastBaseChange _ _

/-! ### Symmetries

The `simp` lemmas of this section have high priority, so that `simp` removes a translation before it
unfolds membership in the strata.
The lemmas on translation by `diag(p^b)` are not `simp` lemmas, since `simp` rewrites the image of
`p` in their statements.
-/

/-- The stratum `S_a` is stable under upper unitriangular matrices over `W(A)[1/p]`. -/
@[simp high]
theorem smul_mem_semiInfiniteWittLatticeSubfunctor_iff
    {u : GL (Fin n) (Localization.Away (p : 𝕎 A.obj))}
    (hu : u ∈ upperUnitriangularGroup (Fin n) _) :
    u • Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A ↔
      Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A := by
  rw [mem_semiInfiniteWittLatticeSubfunctor, mem_semiInfiniteWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [awayNatCastBaseChange_GL_smul, ← UpperUnitriangularGroup.coe_map _ ⟨u, hu⟩,
    hasSemiInfinitePosition_smul_iff (Subtype.property _)]

/-- The subfunctor `S_{≤a}` is stable under upper unitriangular matrices over `W(A)[1/p]`. -/
@[simp high]
theorem smul_mem_semiInfiniteLEWittLatticeSubfunctor_iff
    {u : GL (Fin n) (Localization.Away (p : 𝕎 A.obj))}
    (hu : u ∈ upperUnitriangularGroup (Fin n) _) :
    u • Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A ↔
      Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A := by
  rw [mem_semiInfiniteLEWittLatticeSubfunctor, mem_semiInfiniteLEWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [awayNatCastBaseChange_GL_smul, ← UpperUnitriangularGroup.coe_map _ ⟨u, hu⟩,
    hasSemiInfinitePositionLE_smul_iff (Subtype.property _)]

/-- Translation by `diag(p^b)` carries the stratum `S_a` to `S_{b+a}`. -/
theorem diagGL_smul_mem_semiInfiniteWittLatticeSubfunctor_iff (b : Fin n → ℤ)
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ b i :
        GL (Fin n) (Localization.Away (p : 𝕎 A.obj))) • Λ ∈
          (semiInfiniteWittLatticeSubfunctor p (b + a)).obj A ↔
      Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A := by
  rw [mem_semiInfiniteWittLatticeSubfunctor, mem_semiInfiniteWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  simpa only [awayNatCastBaseChange_GL_smul, map_diagGL, map_zpow,
    Localization.unitsMap_awayNatCastMap_unit p (WittVector.map φ) hξ
      (IsLocalization.Away.algebraMap_isUnit _)] using hasSemiInfinitePosition_diagGL_smul_iff b

/-- Translation by `diag(p^b)` carries `S_{≤a}` to `S_{≤b+a}`. -/
theorem diagGL_smul_mem_semiInfiniteLEWittLatticeSubfunctor_iff (b : Fin n → ℤ)
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ b i :
        GL (Fin n) (Localization.Away (p : 𝕎 A.obj))) • Λ ∈
          (semiInfiniteLEWittLatticeSubfunctor p (b + a)).obj A ↔
      Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A := by
  rw [mem_semiInfiniteLEWittLatticeSubfunctor, mem_semiInfiniteLEWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  simpa only [awayNatCastBaseChange_GL_smul, map_diagGL, map_zpow,
    Localization.unitsMap_awayNatCastMap_unit p (WittVector.map φ) hξ
      (IsLocalization.Away.algebraMap_isUnit _)] using hasSemiInfinitePositionLE_diagGL_smul_iff b

/-! ### Closedness and local closedness -/

/-- Semi-infinite position at most `a` is a closed condition on maps to perfect fields: it asks for
degree `∑ i, a i` and for a bound on the minors on each upper set. -/
private theorem exists_ideal_hasSemiInfinitePositionLE_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      HasSemiInfinitePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
        (Λ.awayNatCastBaseChange (WittVector.map φ)) ↔ I ≤ RingHom.ker φ := by
  choose I hI using fun s : Finset (Fin n) ↦
    exists_ideal_minorSpan_le_iff Λ (Subtype.val : s → Fin n) (∑ i ∈ s, a i)
  let e := PrimeSpectrum.fiberIdempotent (wittDegree Λ).isLocallyConstant (∑ i, a i)
  refine ⟨Ideal.span {1 - e} ⊔ ⨆ (s : Finset (Fin n)) (_ : IsUpperSet (s : Set (Fin n))), I s,
    fun K _ _ _ φ ↦ ?_⟩
  -- The idempotent `e` cuts out the locus of degree `∑ i, a i`.
  have hdeg : (Λ.awayNatCastBaseChange (WittVector.map φ)).degree = ∑ i, a i ↔
      1 - e ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_one, PrimeSpectrum.map_fiberIdempotent_eq_ite,
      LocallyConstant.toFun_eq_coe, wittDegree_comap_bot]
    split_ifs with h <;> simp [h]
  rw [hasSemiInfinitePositionLE_iff_forall_minorSpan_le (WittVector.irreducible p), hdeg]
  simp only [sup_le_iff, iSup₂_le_iff, Ideal.span_singleton_le_iff_mem]
  exact and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ hI s (CharP.cast_eq_zero K p) φ _

/-- Semi-infinite position `a` is an open condition among the maps to perfect fields at which the
position is at most `a`: for every upper set the bound on the minors is attained. -/
private theorem exists_ideal_hasSemiInfinitePosition_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ J : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      HasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
        (Λ.awayNatCastBaseChange (WittVector.map φ)) ↔
      HasSemiInfinitePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
        (Λ.awayNatCastBaseChange (WittVector.map φ)) ∧ ¬ J ≤ RingHom.ker φ := by
  classical
  choose I hI using fun s : Finset (Fin n) ↦
    exists_ideal_minorSpan_le_iff Λ (Subtype.val : s → Fin n) (∑ i ∈ s, a i + 1)
  refine ⟨∏ s ∈ Finset.univ.filter fun s : Finset (Fin n) ↦ IsUpperSet (s : Set (Fin n)), I s,
    fun K _ _ _ φ ↦ ?_⟩
  rw [hasSemiInfinitePosition_iff_forall_not_minorSpan_le (WittVector.irreducible p).not_isUnit,
    (RingHom.ker_isPrime φ).prod_le]
  simp only [Finset.mem_filter_univ, not_exists, not_and]
  exact and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ (hI s (CharP.cast_eq_zero K p) φ _).not

/-- **The subfunctor `S_{≤a}` is closed.** For a lattice `Λ` over `A` there is an ideal `I` of `A`
such that a map `f : A → A'` of coefficient rings carries `Λ` into `S_{≤a}` exactly when it
kills `I`. -/
theorem exists_ideal_map_mem_semiInfiniteLEWittLatticeSubfunctor_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ A'),
      (wittLatticeFunctor p n).map f Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A' ↔
        I ≤ RingHom.ker f.hom.hom := by
  obtain ⟨I, hI⟩ := exists_ideal_hasSemiInfinitePositionLE_iff a Λ
  refine ⟨I, fun {A'} f ↦ ?_⟩
  rw [mem_semiInfiniteLEWittLatticeSubfunctor,
    RingHom.le_ker_iff_forall_perfectField (isReducedFpAlgebra_iff.mp A'.property).2]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp, hI]

/-- **The stratum `S_a` is open in `S_{≤a}`.** For a lattice `Λ` over `A` there is an ideal `J` of
`A` such that a map `f : A → A'` of coefficient rings carries `Λ` into `S_a` exactly when it carries
`Λ` into `S_{≤a}` and `J` generates the unit ideal of `A'`. -/
theorem exists_ideal_map_mem_semiInfiniteWittLatticeSubfunctor_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ J : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ A'),
      (wittLatticeFunctor p n).map f Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A' ↔
        (wittLatticeFunctor p n).map f Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A' ∧
          J.map f.hom.hom = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_ideal_hasSemiInfinitePosition_iff a Λ
  refine ⟨J, fun {A'} f ↦ ?_⟩
  rw [mem_semiInfiniteWittLatticeSubfunctor, mem_semiInfiniteLEWittLatticeSubfunctor,
    Ideal.eq_top_iff_forall_perfectField (isReducedFpAlgebra_iff.mp A'.property).2]
  simp only [← forall_and]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp, hJ,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker]

/-- **The strata are locally closed on the spectrum.** For a lattice `Λ` over `A` the points of
`Spec A` at which `Λ` has semi-infinite position `a` form a locally closed set. -/
theorem exists_isLocallyClosed_hasSemiInfinitePosition_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ Z : Set (PrimeSpectrum A.obj), IsLocallyClosed Z ∧
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        PrimeSpectrum.comap φ ⊥ ∈ Z ↔
          HasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
            (Λ.awayNatCastBaseChange (WittVector.map φ)) := by
  obtain ⟨I, hI⟩ := exists_ideal_hasSemiInfinitePositionLE_iff a Λ
  obtain ⟨J, hJ⟩ := exists_ideal_hasSemiInfinitePosition_iff a Λ
  refine ⟨PrimeSpectrum.zeroLocus I ∩ (PrimeSpectrum.zeroLocus J)ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed, fun K _ _ _ φ ↦ ?_⟩
  rw [hJ, hI, Set.mem_inter_iff, Set.mem_compl_iff, PrimeSpectrum.comap_bot_mem_zeroLocus_iff,
    PrimeSpectrum.comap_bot_mem_zeroLocus_iff]

/-! ### Points over perfect rings and fields -/

/-- **The stratum as an orbit.** Over a perfect ring `A` the points of `S_a` are the lattices
`u diag(p^a) W(A)ⁿ` for upper unitriangular matrices `u` over `W(A)[1/p]`: the position at the maps
to perfect fields determines the lattice up to such a `u`. -/
theorem mem_semiInfiniteWittLatticeSubfunctor_iff_hasSemiInfinitePosition [PerfectRing A.obj p]
    (hξ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p)) :
    Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A ↔ HasSemiInfinitePosition hξ a Λ := by
  refine ⟨fun h ↦ hasSemiInfinitePosition_iff_forall_minorSpan_eq.mpr fun s hs ↦ ?_,
    fun h _ _ _ _ φ ↦ h.awayNatCastBaseChange _ _⟩
  exact minorSpan_eq_span_singleton_zpow_of_forall_perfectField
    (isReducedFpAlgebra_iff.mp A.property).2 hξ fun _ _ _ _ φ ↦ (h φ).minorSpan_eq hs

/-- Over a nonzero ring, a lattice in `S_a` lies in `S_{≤b}` exactly when `a` is below `b` in the
dominance order. -/
theorem mem_semiInfiniteLEWittLatticeSubfunctor_iff_dominates [Nontrivial A.obj]
    (h : Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A) :
    Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p b).obj A ↔ Dominates a b := by
  refine ⟨fun hb ↦ ?_, fun hab ↦ semiInfiniteLEWittLatticeSubfunctor_mono hab _
    (semiInfiniteWittLatticeSubfunctor_le a _ h)⟩
  obtain ⟨K, _, _, _, ⟨φ⟩⟩ :=
    exists_ringHom_perfectField (isReducedFpAlgebra_iff.mp A.property).2
  exact ((h φ).hasSemiInfinitePositionLE_iff_dominates (WittVector.irreducible p).not_isUnit).mp
    (hb φ)

/-- **The strata are disjoint**: over a nonzero ring, a lattice lies in at most one `S_a`. -/
theorem eq_of_mem_semiInfiniteWittLatticeSubfunctor [Nontrivial A.obj]
    (ha : Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A)
    (hb : Λ ∈ (semiInfiniteWittLatticeSubfunctor p b).obj A) : a = b :=
  ((mem_semiInfiniteLEWittLatticeSubfunctor_iff_dominates ha).mp
    (semiInfiniteWittLatticeSubfunctor_le b _ hb)).antisymm
      ((mem_semiInfiniteLEWittLatticeSubfunctor_iff_dominates hb).mp
        (semiInfiniteWittLatticeSubfunctor_le a _ ha))

/-- **The strata which meet a Schubert variety.** Over a nonzero ring, the stratum `S_a` has a point
in relative position at most `μ` to the standard lattice exactly when `a` is majorized by `μ`. -/
theorem exists_mem_semiInfiniteWittLatticeSubfunctor_hasWittRelativePositionLE_iff
    [Nontrivial A.obj] {μ : Fin n → ℤ} :
    (∃ Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A, HasWittRelativePositionLE μ
      (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ) ↔ Majorizes a μ := by
  have hA := (isReducedFpAlgebra_iff.mp A.property).2
  refine ⟨fun ⟨Λ, hΛ, hμ⟩ ↦ ?_, fun h ↦ ⟨diagonal a (IsLocalization.Away.algebraMap_isUnit _),
    diagonal_mem_semiInfiniteWittLatticeSubfunctor a _,
    (hasWittRelativePositionLE_standard_diagonal_iff hA).mpr h⟩⟩
  obtain ⟨K, _, _, _, ⟨φ⟩⟩ := exists_ringHom_perfectField hA
  obtain ⟨ν, hν, hνμ⟩ :=
    hasRelativePositionLE_iff.mp (hasWittRelativePositionLE_iff.mp hμ φ)
  rw [awayNatCastBaseChange_standard] at hν
  exact ((hΛ φ).majorizes hν (WittVector.irreducible p).not_isUnit).trans hνμ

section Field

variable {k : Type u} [Field k] {hk : isReducedFpAlgebra p (CommRingCat.of k)}

open scoped _root_.WittVector in
/-- Over a perfect field `k`, the points of `S_{≤a}` are the lattices over `W(k)` of semi-infinite
position at most `a`. -/
theorem mem_semiInfiniteLEWittLatticeSubfunctor_field_iff [PerfectRing k p]
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj ⟨CommRingCat.of k, hk⟩ ↔
      HasSemiInfinitePositionLE (B := 𝕎 k) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 k)) a Λ :=
  have : CharP k p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isReducedFpAlgebra_iff.mp hk).2
  ⟨fun h ↦ by simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h (RingHom.id k),
    fun h _ _ _ _ φ ↦ h.awayNatCastBaseChange _ _⟩

/-- **The strata exhaust the points over fields.** Over a field `k`, perfect or not, every lattice
lies in `S_a` for exactly one `a`. -/
theorem existsUnique_mem_semiInfiniteWittLatticeSubfunctor
    (Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩) :
    ∃! a, Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj ⟨CommRingCat.of k, hk⟩ := by
  have : Nontrivial (CommRingCat.of k) := ‹Field k›.toNontrivial
  obtain ⟨K, _, _, _, ⟨φ⟩⟩ := exists_ringHom_perfectField (isReducedFpAlgebra_iff.mp hk).2
  obtain ⟨a, ha⟩ := exists_hasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map φ)) (WittVector.irreducible p)
  -- The position at a map to a perfect field only depends on the point of `Spec k` it defines.
  obtain ⟨Z, -, hZ⟩ := exists_isLocallyClosed_hasSemiInfinitePosition_iff a Λ
  have h : Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj ⟨CommRingCat.of k, hk⟩ :=
    fun L _ _ _ ψ ↦ (hZ ψ).mp <| by
      rw [Subsingleton.elim (α := PrimeSpectrum k) (PrimeSpectrum.comap ψ ⊥)
        (PrimeSpectrum.comap φ ⊥)]
      exact (hZ φ).mpr ha
  exact ⟨a, h, fun b hb ↦ eq_of_mem_semiInfiniteWittLatticeSubfunctor hb h⟩

/-- **The closed subfunctor `S_{≤a}` as a union of strata.** Over a field `k`, perfect or not, a
lattice lies in `S_{≤a}` exactly when it lies in `S_b` for some `b` below `a` in the dominance
order. -/
theorem mem_semiInfiniteLEWittLatticeSubfunctor_iff_exists_mem
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj ⟨CommRingCat.of k, hk⟩ ↔
      ∃ b, Λ ∈ (semiInfiniteWittLatticeSubfunctor p b).obj ⟨CommRingCat.of k, hk⟩ ∧
        Dominates b a := by
  have : Nontrivial (CommRingCat.of k) := ‹Field k›.toNontrivial
  obtain ⟨b, hb, -⟩ := existsUnique_mem_semiInfiniteWittLatticeSubfunctor Λ
  exact ⟨fun h ↦ ⟨b, hb, (mem_semiInfiniteLEWittLatticeSubfunctor_iff_dominates hb).mp h⟩,
    fun ⟨_, hc, hca⟩ ↦ (mem_semiInfiniteLEWittLatticeSubfunctor_iff_dominates hc).mpr hca⟩

end Field

end Functor

end TauCeti.AffineGrassmannian
