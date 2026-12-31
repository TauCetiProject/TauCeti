/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Degree
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.SemiInfinite
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.RingTheory.Perfect.Basic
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
locally constant, and the module of minors commutes with base change, so a bound on it says that
finitely many Witt coordinates of each of its elements vanish.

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
* `TauCeti.AffineGrassmannian.exists_mem_semiInfinite_hasWittRelativePositionLE_iff`:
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

/-! ### Bounds on minors are closed conditions -/

section Minors

variable {A : Type*} [CommRing A]

/-- **Divisibility by a power of `p` is a closed condition.** For `d ∈ W(A)[1/p]` and an integer `m`
there is an ideal `I` of `A` such that a ring map `f : A → A'` to a perfect ring with `p = 0`
carries `d` into `p ^ m W(A')` exactly when it kills `I`. -/
theorem exists_ideal_awayNatCastMap_mem_span_zpow_iff (d : Localization.Away (p : 𝕎 A)) (m : ℤ) :
    ∃ I : Ideal A, ∀ {A' : Type*} [CommRing A'] [PerfectRing A' p] (_ : (p : A') = 0)
      (f : A →+* A') (hξ : IsUnit (algebraMap (𝕎 A') (Localization.Away (p : 𝕎 A')) p)),
      Localization.awayNatCastMap p (WittVector.map f) d ∈
        Submodule.span (𝕎 A') {((hξ.unit ^ m : (Localization.Away (p : 𝕎 A'))ˣ) :
          Localization.Away (p : 𝕎 A'))} ↔ I ≤ RingHom.ker f := by
  -- Write `d = x / p ^ k`; the condition is that `p ^ (m + k)` divides `W(f) x`.
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (p : 𝕎 A)) d
  refine ⟨Ideal.span {a | ∃ i < (m + k).toNat, x.coeff i = a}, fun {A'} _ _ hA' f hξ ↦ ?_⟩
  have := isReduced_of_perfectRing A' p
  have hx' : Localization.awayNatCastMap p (WittVector.map f) d * (hξ.unit ^ (k : ℤ) :
      (Localization.Away (p : 𝕎 A'))ˣ) = algebraMap _ _ (WittVector.map f x) := by
    rw [← Localization.awayNatCastMap_algebraMap, ← hx, map_mul,
      Localization.awayNatCastMap_algebraMap]
    simp
  rw [Ideal.span_le, Submodule.mem_span_singleton]
  trans ∀ i < (m + k).toNat, x.coeff i ∈ RingHom.ker f
  · rw [← WittVector.map_mem_span_p_pow_iff hA', Ideal.mem_span_singleton,
      ← (FaithfulSMul.algebraMap_injective (𝕎 A') _).val_inv_zpow_mul_algebraMap_mem_range_iff
        hξ.unit_spec.symm, RingHom.mem_range]
    refine exists_congr fun r ↦ ?_
    rw [← hx', Units.eq_inv_mul_iff_mul_eq, _root_.zpow_add, Units.val_mul, mul_right_comm,
      Units.mul_left_inj, Algebra.smul_def, mul_comm]
  · exact ⟨by rintro h _ ⟨i, hi, rfl⟩; exact h i hi, fun h i hi ↦ h ⟨i, hi, rfl⟩⟩

/-- **Bounds on minors are closed conditions.** For a lattice `Λ` over `A`, coordinates `c` and an
integer `m` there is an ideal `I` of `A` such that a ring map `f : A → A'` to a perfect ring with
`p = 0` carries the module of minors of `Λ` on `c` into `p ^ m W(A')` exactly when it kills `I`. -/
theorem exists_ideal_minorSpan_le_iff {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A)))
    (c : κ → ι) (m : ℤ) :
    ∃ I : Ideal A, ∀ {A' : Type*} [CommRing A'] [PerfectRing A' p]
      [FaithfulSMul (𝕎 A') (Localization.Away (p : 𝕎 A'))] (_ : (p : A') = 0) (f : A →+* A')
      (hξ : IsUnit (algebraMap (𝕎 A') (Localization.Away (p : 𝕎 A')) p)),
      minorSpan (Λ.awayNatCastBaseChange (WittVector.map f)) c ≤
        Submodule.span (𝕎 A') {((hξ.unit ^ m : (Localization.Away (p : 𝕎 A'))ˣ) :
          Localization.Away (p : 𝕎 A'))} ↔ I ≤ RingHom.ker f := by
  choose I hI using fun d : Localization.Away (p : 𝕎 A) ↦
    exists_ideal_awayNatCastMap_mem_span_zpow_iff d m
  refine ⟨⨆ d ∈ minorSpan Λ c, I d, fun {A'} _ _ _ hA' f hξ ↦ ?_⟩
  rw [minorSpan_awayNatCastBaseChange, Submodule.span_le, Set.image_subset_iff, iSup₂_le_iff]
  exact forall₂_congr fun d _ ↦ hI d hA' f hξ

/-- **A power of `p` generates a module of minors as soon as it does at perfect fields.** Let `Λ` be
a lattice over a perfect ring `A` with `p = 0`. If the module of minors of `Λ` on the coordinates
`c` is generated by `p ^ m` after base change to every perfect field, then it is generated by
`p ^ m`. -/
theorem minorSpan_eq_span_zpow_of_forall_perfectField {A : Type u} [CommRing A] [PerfectRing A p]
    (hA : (p : A) = 0) {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    {c : κ → ι} {m : ℤ} (hξ : IsUnit (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)) p))
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      minorSpan (Λ.awayNatCastBaseChange (WittVector.map φ)) c =
        Submodule.span (𝕎 K) {(((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)).unit ^ m :
            (Localization.Away (p : 𝕎 K))ˣ) : Localization.Away (p : 𝕎 K))}) :
    minorSpan Λ c = Submodule.span (𝕎 A)
      {((hξ.unit ^ m : (Localization.Away (p : 𝕎 A))ˣ) : Localization.Away (p : 𝕎 A))} := by
  have := isReduced_of_perfectRing A p
  have hle : minorSpan Λ c ≤ Submodule.span (𝕎 A)
      {((hξ.unit ^ m : (Localization.Away (p : 𝕎 A))ˣ) : Localization.Away (p : 𝕎 A))} := by
    obtain ⟨I, hI⟩ := exists_ideal_minorSpan_le_iff Λ c m
    have hid := hI hA (RingHom.id A) hξ
    rw [WittVector.map_id, awayNatCastBaseChange_id] at hid
    refine hid.mpr fun a ha ↦ ?_
    exact eq_zero_of_forall_map_perfectField_eq_zero p hA fun K _ _ _ φ ↦
      (hI (CharP.cast_eq_zero K p) φ _).mp (h φ).le ha
  refine hle.antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  -- The multipliers of `p ^ m` into the module of minors form an ideal of `W(A)`. If it is proper,
  -- the zeroth coordinates of its elements vanish at some perfect field.
  let 𝔞 : Ideal (𝕎 A) := (minorSpan Λ c).comap (LinearMap.toSpanSingleton (𝕎 A) _
    ((hξ.unit ^ m : (Localization.Away (p : 𝕎 A))ˣ) : Localization.Away (p : 𝕎 A)))
  suffices h𝔞 : 𝔞 = ⊤ by simpa [𝔞] using (Ideal.eq_top_iff_one 𝔞).mp h𝔞
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA
  refine WittVector.map_constantCoeff_eq_top_iff.mp <|
    (Ideal.eq_top_iff_forall_perfectField hA).mpr fun K _ _ _ φ h𝔞φ ↦ ?_
  have hK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  suffices hlt : minorSpan (Λ.awayNatCastBaseChange (WittVector.map φ)) c ≤ Submodule.span (𝕎 K)
      {((hK.unit ^ (m + 1) : (Localization.Away (p : 𝕎 K))ˣ) : Localization.Away (p : 𝕎 K))} by
    rw [h φ, hK.span_unit_zpow_le_iff (WittVector.irreducible p).not_isUnit] at hlt
    omega
  rw [minorSpan_awayNatCastBaseChange, Submodule.span_le]
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp (hle hd)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp <|
    (WittVector.map_mem_span_p_pow_iff (CharP.cast_eq_zero K p) φ x 1).mpr fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact h𝔞φ (Ideal.mem_map_of_mem WittVector.constantCoeff (by simpa [𝔞] using hd))
  refine Submodule.mem_span_singleton.mpr ⟨y, ?_⟩
  have hu : Localization.awayNatCastMap p (WittVector.map φ)
      ((hξ.unit ^ m : (Localization.Away (p : 𝕎 A))ˣ) : Localization.Away (p : 𝕎 A)) =
        ((hK.unit ^ m : (Localization.Away (p : 𝕎 K))ˣ) : Localization.Away (p : 𝕎 K)) := by
    rw [← Localization.unitsMap_awayNatCastMap_unit p (WittVector.map φ) hξ hK, ← map_zpow,
      Units.coe_map, MonoidHom.coe_ofClass]
  rw [Localization.awayNatCastMap_smul, hy, hu, pow_one, mul_comm _ y, mul_smul,
    Algebra.smul_def (p : 𝕎 K), _root_.zpow_add, zpow_one, Units.val_mul, IsUnit.unit_spec,
    mul_comm]

end Minors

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
theorem mem_semiInfiniteWittLatticeSubfunctor :
    Λ ∈ (semiInfiniteWittLatticeSubfunctor p a).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        HasSemiInfinitePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
          (Λ.awayNatCastBaseChange (WittVector.map φ)) :=
  Iff.rfl

/-- A lattice lies in `S_{≤a}` exactly when its base change to every perfect field has semi-infinite
position at most `a`. -/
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

/-! ### Symmetries -/

/-- The stratum `S_a` is stable under upper unitriangular matrices over `W(A)[1/p]`. -/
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
theorem smul_mem_semiInfiniteLEWittLatticeSubfunctor_iff
    {u : GL (Fin n) (Localization.Away (p : 𝕎 A.obj))}
    (hu : u ∈ upperUnitriangularGroup (Fin n) _) :
    u • Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A ↔
      Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj A := by
  rw [mem_semiInfiniteLEWittLatticeSubfunctor, mem_semiInfiniteLEWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [awayNatCastBaseChange_GL_smul, ← UpperUnitriangularGroup.coe_map _ ⟨u, hu⟩,
    hasSemiInfinitePositionLE_smul_iff (Subtype.property _)]

/-! ### Closedness and local closedness -/

/-- Semi-infinite position at most `a` is a closed condition on maps to perfect fields: it asks for
degree `∑ i, a i` and for a bound on the minors on each upper set. -/
private theorem exists_ideal_hasSemiInfinitePositionLE_iff (a : Fin n → ℤ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      HasSemiInfinitePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) a
        (Λ.awayNatCastBaseChange (WittVector.map φ)) ↔ I ≤ RingHom.ker φ := by
  choose I hI using fun s : Finset (Fin n) ↦
    exists_ideal_minorSpan_le_iff.{u, 0, 0, u} Λ (Subtype.val : s → Fin n) (∑ i ∈ s, a i)
  let e := PrimeSpectrum.fiberIdempotent (wittDegree Λ).isLocallyConstant (∑ i, a i)
  refine ⟨Ideal.span {1 - e} ⊔ ⨆ (s : Finset (Fin n)) (_ : IsUpperSet (s : Set (Fin n))), I s,
    fun K _ _ _ φ ↦ ?_⟩
  rw [hasSemiInfinitePositionLE_iff_forall_minorSpan_le (WittVector.irreducible p), sup_le_iff,
    Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one, sub_eq_zero,
    PrimeSpectrum.map_fiberIdempotent_eq_ite, LocallyConstant.toFun_eq_coe, wittDegree_comap_bot,
    iSup₂_le_iff]
  refine and_congr (by split_ifs with h <;> simp [h]) (forall₂_congr fun s _ ↦ ?_)
  exact hI s (CharP.cast_eq_zero K p) φ _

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
    exists_ideal_minorSpan_le_iff.{u, 0, 0, u} Λ (Subtype.val : s → Fin n) (∑ i ∈ s, a i + 1)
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
  exact minorSpan_eq_span_zpow_of_forall_perfectField (isReducedFpAlgebra_iff.mp A.property).2 hξ
    fun _ _ _ _ φ ↦ (h φ).minorSpan_eq hs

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
theorem exists_mem_semiInfinite_hasWittRelativePositionLE_iff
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

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {hk : isReducedFpAlgebra p (CommRingCat.of k)}

/-- Over a perfect field `k`, the points of `S_{≤a}` are the lattices over `W(k)` of semi-infinite
position at most `a`. -/
theorem mem_semiInfiniteLEWittLatticeSubfunctor_field_iff
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (semiInfiniteLEWittLatticeSubfunctor p a).obj ⟨CommRingCat.of k, hk⟩ ↔
      HasSemiInfinitePositionLE (B := 𝕎 k) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 k)) a Λ :=
  ⟨fun h ↦ by simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h (RingHom.id k),
    fun h _ _ _ _ φ ↦ h.awayNatCastBaseChange _ _⟩

omit [CharP k p] [PerfectRing k p] in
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

end Field

end Functor

end TauCeti.AffineGrassmannian
