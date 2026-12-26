/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
public import TauCeti.RingTheory.PicardGroup.RankOne
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Decomposition
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Idempotent
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The determinant of a finite projective module of varying rank

Let `P` be a finite projective module over a commutative ring `R`. Its rank is a locally constant
function on `Spec R` with finitely many values, but it need not be constant: over `k × k` the
module `k × k²` has rank `1` at one point and `2` at the other, and no single exterior power of it
of positive degree is invertible. The clopen fibre of the rank at `n` is the basic open set of an
idempotent `eₙ = TauCeti.rankIdempotent R P n`, and the **determinant** of `P` is the submodule

  `det P = ⨆ n, eₙ • ⋀ⁿ P`

of the exterior algebra of `P` (`TauCeti.projectiveDeterminant`): over the locus where `P` has
rank `n` it is the top exterior power `⋀ⁿ P`. No decomposition of `Spec R` is chosen. An element
lies in `det P` exactly when each `eₙ • x` lies in `⋀ⁿ P`
(`TauCeti.mem_projectiveDeterminant_iff`), and for every finite set `s` of natural numbers
containing the ranks of `P` the determinant is the product of the pieces `eₙ • ⋀ⁿ P`, `n ∈ s`
(`TauCeti.projectiveDeterminantEquivPi`). Hence it is an invertible module: at each prime exactly
one piece survives, of rank `binom(n, n) = 1`. When `P` has constant rank `r` the determinant is
`⋀ʳ P` itself (`TauCeti.projectiveDeterminant_constantRank`).

The determinant is functorial for linear maps between modules of equal rank at every prime,
through the map of exterior algebras (`LinearMap.projectiveDeterminantMap`). It turns direct
sums into tensor products via the wedge product isomorphism `a ⊗ b ↦ a ∧ b`

  `det P ⊗ det Q ≃ det (P × Q)`

(`TauCeti.projectiveDeterminantProdEquiv`), the factor from `P` first. Over the locus where `P`
and `Q` have ranks `i` and `j`, the module `P × Q` has rank `i + j`, and the wedge product
`⋀ⁱ P ⊗ ⋀ʲ Q → ⋀ⁱ⁺ʲ (P × Q)` is onto there because every other summand of the exterior sum
formula `⋀ⁿ (P × Q) ≅ ⨁ ⋀ˡ P ⊗ ⋀ⁿ⁻ˡ Q` vanishes over it. Both `det P ⊗ det Q` and `det (P × Q)`
are invertible, and a surjective linear map between invertible modules is bijective.

This is the ring-level determinant line of a finite projective module, the input for the
determinant `K₀(R) → Pic(R)` and for determinant lines of perfect complexes.

## Main definitions

* `TauCeti.projectiveDeterminant R P`: the determinant `⨆ n, eₙ • ⋀ⁿ P` of `P`, an invertible
  `R`-module.
* `TauCeti.projectiveDeterminantEquivPi`: the decomposition of `det P` into its rank pieces.
* `LinearMap.projectiveDeterminantMap`: the determinant map on modules of equal local rank.
* `LinearEquiv.projectiveDeterminantCongr`: the isomorphism of determinants induced by an
  isomorphism.
* `TauCeti.projectiveDeterminantEquivOfSubsingleton`: the determinant of the zero module is `R`.
* `TauCeti.projectiveDeterminantProdEquiv`: the isomorphism `det P ⊗ det Q ≃ det (P × Q)`.

## Main results

* `TauCeti.mem_projectiveDeterminant_iff`: the elements of `det P` are those `x` with
  `eₙ • x ∈ ⋀ⁿ P` for every `n`.
* `TauCeti.rankAtStalk_projectiveDeterminant`: the determinant has rank one at every prime, and
  `TauCeti.instInvertibleProjectiveDeterminant` makes it an invertible module.
* `TauCeti.projectiveDeterminant_constantRank`: in constant rank `r`, `det P = ⋀ʳ P`.
* `TauCeti.span_image_projectiveDeterminantOfExteriorPower_ιMulti_eq_top_iff`: in constant rank `r`,
  the wedges of `r` vectors from a set span `det P` exactly when the set spans `P`.
* `TauCeti.mul_ι_eq_zero_of_mem_projectiveDeterminant`: the product of an element of `det P` with a
  vector of `P` vanishes in the exterior algebra.
* `TauCeti.coe_projectiveDeterminantProdEquiv_tmul`: the direct-sum isomorphism is the wedge
  product.

## References

* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), Chapter I.
* The Stacks Project, Tag 0FJ9 (the determinant of a finite locally free module).
-/

public section

open scoped Pointwise TensorProduct

open Module PrimeSpectrum

namespace TauCeti

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
  [Module.Projective R Q]

/-! ### The determinant -/

section projectiveDeterminant

variable (R P) in
/-- The ranks of `P` lie in the finite set enumerating them. -/
private theorem range_rankAtStalk_subset_toFinset :
    Set.range (rankAtStalk (R := R) P) ⊆ (finite_range_rankAtStalk (R := R) (P := P)).toFinset :=
  by simp

variable (R P) in
/-- The **determinant** of a finite projective module `P` of possibly varying rank: the submodule
`⨆ n, eₙ • ⋀ⁿ P` of the exterior algebra, where `eₙ` is the rank idempotent of `P` at `n`. Over the
clopen locus where `P` has rank `n` it is the top exterior power `⋀ⁿ P`. It is an invertible module
(`TauCeti.instInvertibleProjectiveDeterminant`). -/
noncomputable def projectiveDeterminant : Submodule R (ExteriorAlgebra R P) :=
  ⨆ n : ℕ, rankIdempotent R P n • ⋀[R]^n P

variable (R P) in
/-- The defining equation `det P = ⨆ n, eₙ • ⋀ⁿ P` of the determinant. -/
theorem projectiveDeterminant_def :
    projectiveDeterminant R P = ⨆ n : ℕ, rankIdempotent R P n • ⋀[R]^n P :=
  (rfl)

/-- The piece `eₙ • x` of an element `x` of `⋀ⁿ P` lies in the determinant. -/
theorem rankIdempotent_smul_mem_projectiveDeterminant {n : ℕ} {x : ExteriorAlgebra R P}
    (hx : x ∈ ⋀[R]^n P) : rankIdempotent R P n • x ∈ projectiveDeterminant R P :=
  Submodule.mem_iSup_of_mem n (Submodule.smul_mem_pointwise_smul x _ _ hx)

/-- **Elements of the determinant**: `x` lies in `det P` exactly when its piece `eₙ • x` lies in
`⋀ⁿ P` for every `n`. -/
theorem mem_projectiveDeterminant_iff {x : ExteriorAlgebra R P} :
    x ∈ projectiveDeterminant R P ↔ ∀ n, rankIdempotent R P n • x ∈ ⋀[R]^n P := by
  refine ⟨fun hx n ↦ ?_, fun h ↦ ?_⟩
  · refine Submodule.iSup_induction _ (motive := fun y ↦ rankIdempotent R P n • y ∈ ⋀[R]^n P) hx
      (fun m y hy ↦ ?_) (by simp) fun y z hy hz ↦ by simpa only [smul_add] using add_mem hy hz
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [smul_smul]
    obtain rfl | hnm := eq_or_ne n m
    · rw [(isIdempotentElem_rankIdempotent n).eq]
      exact Submodule.smul_mem _ _ hz
    · rw [rankIdempotent_mul_rankIdempotent_of_ne hnm, zero_smul]
      exact zero_mem _
  · rw [← sum_rankIdempotent_smul (P := P)
      (range_rankAtStalk_subset_toFinset R P) x]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [← (isIdempotentElem_rankIdempotent (R := R) (P := P) n).eq, mul_smul]
    exact rankIdempotent_smul_mem_projectiveDeterminant (h n)

/-- **The determinant in constant rank**: if `P` has rank `r` at every prime, its determinant is
the top exterior power `⋀ʳ P`. -/
theorem projectiveDeterminant_constantRank {r : ℕ}
    (h : ∀ p : PrimeSpectrum R, rankAtStalk (R := R) P p = r) :
    projectiveDeterminant R P = ⋀[R]^r P := by
  have hr : rankIdempotent R P r = 1 := rankIdempotent_eq_one_iff.2 h
  have hn {n : ℕ} (hn : n ≠ r) : rankIdempotent R P n = 0 :=
    rankIdempotent_eq_zero_iff.2 fun ⟨p, hp⟩ ↦ hn (hp.symm.trans (h p))
  ext x
  rw [mem_projectiveDeterminant_iff]
  refine ⟨fun hx ↦ by simpa [hr] using hx r, fun hx n ↦ ?_⟩
  obtain rfl | hnr := eq_or_ne n r
  · simpa [hr] using hx
  · simp [hn hnr]

/-- The piece `eₙ • x ∈ ⋀ⁿ P` of an element `x` of the determinant. -/
noncomputable def projectiveDeterminantComponent (n : ℕ) :
    projectiveDeterminant R P →ₗ[R] ⋀[R]^n P :=
  LinearMap.codRestrict _ (rankIdempotent R P n • (projectiveDeterminant R P).subtype)
    fun x ↦ mem_projectiveDeterminant_iff.1 x.property n

@[simp]
theorem coe_projectiveDeterminantComponent (n : ℕ) (x : projectiveDeterminant R P) :
    (projectiveDeterminantComponent n x : ExteriorAlgebra R P) = rankIdempotent R P n • (x : _) :=
  (rfl)

/-- The projections onto the rank loci jointly determine a determinant element. -/
theorem projectiveDeterminant.ext_component {x y : projectiveDeterminant R P}
    (h : ∀ n, projectiveDeterminantComponent n x = projectiveDeterminantComponent n y) :
    x = y := by
  apply Subtype.ext
  rw [← sum_rankIdempotent_smul (P := P) (range_rankAtStalk_subset_toFinset R P) x.val,
    ← sum_rankIdempotent_smul (P := P) (range_rankAtStalk_subset_toFinset R P) y.val]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg Subtype.val (h n)

/-- Project an exterior power onto the part supported on the corresponding rank locus,
viewed as a submodule of the determinant line. -/
noncomputable def projectiveDeterminantOfExteriorPower (n : ℕ) :
    ⋀[R]^n P →ₗ[R] projectiveDeterminant R P :=
  LinearMap.codRestrict _ (rankIdempotent R P n • (⋀[R]^n P).subtype)
    fun x ↦ rankIdempotent_smul_mem_projectiveDeterminant x.property

@[simp]
theorem coe_projectiveDeterminantOfExteriorPower (n : ℕ) (x : ⋀[R]^n P) :
    (projectiveDeterminantOfExteriorPower n x : ExteriorAlgebra R P) =
      rankIdempotent R P n • (x : ExteriorAlgebra R P) :=
  (rfl)

@[simp]
theorem projectiveDeterminantOfExteriorPower_component (n : ℕ) (x : projectiveDeterminant R P) :
    projectiveDeterminantOfExteriorPower n (projectiveDeterminantComponent n x) =
      rankIdempotent R P n • x := by
  apply Subtype.ext
  simp [smul_smul, (isIdempotentElem_rankIdempotent n).eq]

@[simp]
theorem projectiveDeterminantComponent_ofExteriorPower (n : ℕ) (x : ⋀[R]^n P) :
    projectiveDeterminantComponent n (projectiveDeterminantOfExteriorPower n x) =
      rankIdempotent R P n • x := by
  apply Subtype.ext
  simp [smul_smul, (isIdempotentElem_rankIdempotent n).eq]

/-- If `P` has rank `r` at every prime, the map from the top exterior power `⋀ʳ P` to the
determinant of `P` is bijective. -/
theorem projectiveDeterminantOfExteriorPower_bijective {r : ℕ}
    (h : ∀ p : PrimeSpectrum R, rankAtStalk (R := R) P p = r) :
    Function.Bijective (projectiveDeterminantOfExteriorPower (R := R) (P := P) r) :=
  Function.bijective_iff_has_inverse.2 ⟨projectiveDeterminantComponent r,
    fun x ↦ by simp [rankIdempotent_eq_one_iff.2 h],
    fun x ↦ by simp [rankIdempotent_eq_one_iff.2 h]⟩

/-- **Wedges that generate the determinant.** Let `P` be a finite projective module of constant rank
`r`. The wedges `v₁ ∧ ⋯ ∧ v_r` of vectors from a set `s` span the determinant of `P` exactly when
`s` spans `P`. -/
theorem span_image_projectiveDeterminantOfExteriorPower_ιMulti_eq_top_iff {r : ℕ}
    (h : ∀ p : PrimeSpectrum R, rankAtStalk (R := R) P p = r) {s : Set P} :
    Submodule.span R
        ((fun v ↦ projectiveDeterminantOfExteriorPower r (exteriorPower.ιMulti R r v)) ''
          {v : Fin r → P | Set.range v ⊆ s}) = ⊤ ↔
      Submodule.span R s = ⊤ := by
  rw [← exteriorPower.span_image_ιMulti_eq_top_iff_of_rankAtStalk_eq h, ← Set.image_image,
    ← LinearMap.map_span]
  exact Submodule.map_eq_top_iff
    (e := LinearEquiv.ofBijective _ (projectiveDeterminantOfExteriorPower_bijective h))

theorem projectiveDeterminantComponent_ofExteriorPower_of_ne {m n : ℕ} (h : m ≠ n)
    (x : ⋀[R]^n P) :
    projectiveDeterminantComponent m (projectiveDeterminantOfExteriorPower n x) = 0 := by
  apply Subtype.ext
  simp [smul_smul, rankIdempotent_mul_rankIdempotent_of_ne h]

/-- The `n`th component of the decomposition of the determinant into rank pieces. -/
private noncomputable def toPiece (n : ℕ) :
    projectiveDeterminant R P →ₗ[R] ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P))) :=
  LinearMap.codRestrict _ (projectiveDeterminantComponent n) fun x ↦
    (isIdempotentElem_rankIdempotent n).mem_smul_top_iff_smul_eq_self.2 <| Subtype.ext <| by
      simp [smul_smul, (isIdempotentElem_rankIdempotent n).eq]

private theorem coe_coe_toPiece (n : ℕ) (x : projectiveDeterminant R P) :
    ((toPiece n x : ⋀[R]^n P) : ExteriorAlgebra R P) = rankIdempotent R P n • (x : _) :=
  (rfl)

/-- An element of the rank piece `eₙ • ⋀ⁿ P` is fixed by `eₙ`. -/
private theorem rankIdempotent_smul_coe_coe {n : ℕ}
    (y : ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P)))) :
    rankIdempotent R P n • ((y : ⋀[R]^n P) : ExteriorAlgebra R P) =
      ((y : ⋀[R]^n P) : ExteriorAlgebra R P) :=
  congr(((($((isIdempotentElem_rankIdempotent n).smul_eq_self_of_mem_smul_top y.property) :
    ⋀[R]^n P)) : ExteriorAlgebra R P))

/-- The sum of a family of rank pieces lies in the determinant. -/
private theorem sum_mem_projectiveDeterminant {s : Finset ℕ}
    (y : Π n : s, ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P)))) :
    ∑ n : s, ((y n : ⋀[R]^n P) : ExteriorAlgebra R P) ∈ projectiveDeterminant R P :=
  Submodule.sum_mem _ fun n _ ↦ by
    rw [← rankIdempotent_smul_coe_coe (y n)]
    exact rankIdempotent_smul_mem_projectiveDeterminant (y n : ⋀[R]^n P).property

/-- The piece at `n` of the sum of a family of rank pieces is its `n`th member. -/
private theorem rankIdempotent_smul_sum {s : Finset ℕ}
    (y : Π n : s, ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P)))) (n : s) :
    rankIdempotent R P n • ∑ m : s, ((y m : ⋀[R]^m P) : ExteriorAlgebra R P) =
      ((y n : ⋀[R]^n P) : ExteriorAlgebra R P) := by
  rw [Finset.smul_sum, Finset.sum_eq_single_of_mem n (Finset.mem_univ _) fun m _ hmn ↦ ?_,
    rankIdempotent_smul_coe_coe]
  rw [← rankIdempotent_smul_coe_coe (y m), smul_smul,
    rankIdempotent_mul_rankIdempotent_of_ne (Subtype.coe_injective.ne hmn.symm), zero_smul]

variable (R P) in
/-- **The rank decomposition of the determinant**: for a finite set `s` containing every rank of
`P`, the determinant is the product of its pieces `eₙ • ⋀ⁿ P`, `n ∈ s`, via `x ↦ (eₙ • x)ₙ`. -/
noncomputable def projectiveDeterminantEquivPi (s : Finset ℕ)
    (hs : Set.range (rankAtStalk (R := R) P) ⊆ s) :
    projectiveDeterminant R P ≃ₗ[R]
      Π n : s, ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P))) := by
  classical
  refine .ofBijective (LinearMap.pi fun n : s ↦ toPiece (R := R) (P := P) n)
    ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · rw [← sum_rankIdempotent_smul (P := P) hs (x : ExteriorAlgebra R P),
      ← sum_rankIdempotent_smul (P := P) hs (y : ExteriorAlgebra R P), ← Finset.sum_coe_sort s,
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simpa [coe_coe_toPiece] using congr(((($hxy n : ⋀[R]^n P)) : ExteriorAlgebra R P))
  -- The preimage of `y` is the sum of its components.
  exact ⟨⟨_, sum_mem_projectiveDeterminant y⟩,
    funext fun n ↦ Subtype.ext (Subtype.ext (rankIdempotent_smul_sum y n))⟩

@[simp]
theorem coe_coe_projectiveDeterminantEquivPi_apply (s : Finset ℕ)
    (hs : Set.range (rankAtStalk (R := R) P) ⊆ s) (x : projectiveDeterminant R P) (n : s) :
    ((projectiveDeterminantEquivPi R P s hs x n : ⋀[R]^n P) : ExteriorAlgebra R P) =
      rankIdempotent R P n • (x : ExteriorAlgebra R P) :=
  (rfl)

/-- The inverse of the rank decomposition adds up the rank pieces. -/
@[simp]
theorem coe_projectiveDeterminantEquivPi_symm_apply (s : Finset ℕ)
    (hs : Set.range (rankAtStalk (R := R) P) ⊆ s)
    (y : Π n : s, ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P)))) :
    ((projectiveDeterminantEquivPi R P s hs).symm y : ExteriorAlgebra R P) =
      ∑ n : s, ((y n : ⋀[R]^n P) : ExteriorAlgebra R P) :=
  congrArg Subtype.val <|
    (LinearEquiv.symm_apply_eq (y := ⟨_, sum_mem_projectiveDeterminant y⟩) _).2 <|
      funext fun n ↦ Subtype.ext (Subtype.ext (rankIdempotent_smul_sum y n).symm)

instance : Module.Finite R (projectiveDeterminant R P) :=
  .equiv (projectiveDeterminantEquivPi R P _ (range_rankAtStalk_subset_toFinset R P)).symm

instance : Module.Projective R (projectiveDeterminant R P) :=
  .of_equiv (projectiveDeterminantEquivPi R P _ (range_rankAtStalk_subset_toFinset R P)).symm

/-- **The determinant has rank one** at every prime: there, exactly one piece `eₙ • ⋀ⁿ P`
survives, for `n` the rank of `P`, and it has rank `binom(n, n) = 1`. -/
@[simp]
theorem rankAtStalk_projectiveDeterminant :
    rankAtStalk (R := R) (projectiveDeterminant R P) = 1 := by
  classical
  ext p
  set s := (finite_range_rankAtStalk (R := R) (P := P)).toFinset
  have hs : Set.range (rankAtStalk (R := R) P) ⊆ s := by simp [s]
  rw [congrFun (rankAtStalk_eq_of_equiv
      (N := Π n : s, ↥(rankIdempotent R P n • (⊤ : Submodule R (⋀[R]^n P))))
      (projectiveDeterminantEquivPi R P s hs)) p,
    rankAtStalk_pi, finsum_eq_sum_of_fintype]
  simp_rw [rankAtStalk_smul_top (isIdempotentElem_rankIdempotent _), rankIdempotent_mem_iff,
    exteriorPower.rankAtStalk_eq_choose]
  have hp : rankAtStalk (R := R) P p ∈ s := hs ⟨p, rfl⟩
  rw [Finset.sum_eq_single_of_mem ⟨_, hp⟩ (Finset.mem_univ _) fun n _ hn ↦ by
    simp [Ne.symm (Subtype.coe_injective.ne hn)]]
  simp

/-- The determinant of a finite projective module is an invertible module. -/
instance instInvertibleProjectiveDeterminant : Module.Invertible R (projectiveDeterminant R P) :=
  .of_rankAtStalk_eq_one fun p ↦ by simp

/-- A finite ordered basis trivializes the determinant line by its top exterior vector. -/
noncomputable def _root_.Module.Basis.projectiveDeterminantEquiv
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R P) :
    projectiveDeterminant R P ≃ₗ[R] R :=
  have := Module.Free.of_basis b
  LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank (r := finrank R P)
    fun p ↦ by simp [rankAtStalk_eq_finrank_of_free]) ≪≫ₗ b.exteriorPowerFinrankEquiv

/-- On the top exterior power the trivialization is the usual basis trivialization. -/
@[simp]
theorem _root_.Module.Basis.projectiveDeterminantEquiv_ofExteriorPower
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R P) (x : ⋀[R]^(finrank R P) P) :
    b.projectiveDeterminantEquiv (projectiveDeterminantOfExteriorPower _ x) =
      b.exteriorPowerFinrankEquiv x := by
  have := Module.Free.of_basis b
  have h : rankIdempotent R P (finrank R P) = 1 :=
    rankIdempotent_eq_one_iff.mpr fun p ↦ by simp [rankAtStalk_eq_finrank_of_free]
  rw [Module.Basis.projectiveDeterminantEquiv, LinearEquiv.trans_apply]
  exact congrArg b.exteriorPowerFinrankEquiv (Subtype.ext (by simp [h]))

@[simp]
theorem _root_.Module.Basis.coe_projectiveDeterminantEquiv_symm_apply
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R P) (a : R) :
    (b.projectiveDeterminantEquiv.symm a : ExteriorAlgebra R P) =
      (b.exteriorPowerFinrankEquiv.symm a : ExteriorAlgebra R P) := by
  simp [Module.Basis.projectiveDeterminantEquiv]

end projectiveDeterminant

/-! ### Functoriality for maps of equal local rank -/

section congr

/-- Equal local ranks ensure that the exterior map preserves the determinant submodules. -/
theorem _root_.LinearMap.map_mem_projectiveDeterminant (f : P →ₗ[R] Q)
    (h : rankAtStalk (R := R) P = rankAtStalk Q) {x : ExteriorAlgebra R P}
    (hx : x ∈ projectiveDeterminant R P) :
    ExteriorAlgebra.map f x ∈ projectiveDeterminant R Q := by
  rw [mem_projectiveDeterminant_iff] at hx ⊢
  intro n
  rw [← rankIdempotent_eq_of_rankAtStalk_eq h n, ← map_smul]
  exact f.exteriorAlgebra_map_mem_exteriorPower (hx n)

/-- The **determinant map** of a linear map between finite projectives of equal local rank.
On the rank-`n` locus it acts by the `n`th exterior power, even for noninvertible maps. -/
noncomputable def _root_.LinearMap.projectiveDeterminantMap (f : P →ₗ[R] Q)
    (h : rankAtStalk (R := R) P = rankAtStalk Q) :
    projectiveDeterminant R P →ₗ[R] projectiveDeterminant R Q :=
  (ExteriorAlgebra.map f).toLinearMap.restrict fun _ hx ↦ f.map_mem_projectiveDeterminant h hx

@[simp]
theorem _root_.LinearMap.coe_projectiveDeterminantMap_apply (f : P →ₗ[R] Q)
    (h : rankAtStalk (R := R) P = rankAtStalk Q) (x : projectiveDeterminant R P) :
    (f.projectiveDeterminantMap h x : ExteriorAlgebra R Q) = ExteriorAlgebra.map f x :=
  (rfl)

/-- On the image of `⋀ⁿ P` in the determinant, the determinant map is the `n`th exterior power. -/
@[simp]
theorem _root_.LinearMap.projectiveDeterminantMap_ofExteriorPower (f : P →ₗ[R] Q)
    (h : rankAtStalk (R := R) P = rankAtStalk Q) (n : ℕ) (x : ⋀[R]^n P) :
    f.projectiveDeterminantMap h (projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n (exteriorPower.map n f x) := by
  apply Subtype.ext
  simp [exteriorPower.coe_map, rankIdempotent_eq_of_rankAtStalk_eq h]

/-- The rank-`n` component of the determinant map is induced by the `n`th exterior power. -/
@[simp]
theorem _root_.LinearMap.projectiveDeterminantComponent_projectiveDeterminantMap
    (f : P →ₗ[R] Q) (h : rankAtStalk (R := R) P = rankAtStalk Q)
    (n : ℕ) (x : projectiveDeterminant R P) :
    projectiveDeterminantComponent n (f.projectiveDeterminantMap h x) =
      exteriorPower.map n f (projectiveDeterminantComponent n x) := by
  apply Subtype.ext
  simp [exteriorPower.coe_map, rankIdempotent_eq_of_rankAtStalk_eq h]

@[simp]
theorem _root_.LinearMap.projectiveDeterminantMap_id :
    (LinearMap.id : P →ₗ[R] P).projectiveDeterminantMap rfl = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- Determinant maps preserve composition when all three modules have equal local rank. -/
theorem _root_.LinearMap.projectiveDeterminantMap_comp {Q' : Type*} [AddCommGroup Q']
    [Module R Q'] [Module.Finite R Q'] [Module.Projective R Q'] (g : Q →ₗ[R] Q') (f : P →ₗ[R] Q)
    (hg : rankAtStalk (R := R) Q = rankAtStalk Q') (hf : rankAtStalk (R := R) P = rankAtStalk Q) :
    (g ∘ₗ f).projectiveDeterminantMap (hf.trans hg) =
      g.projectiveDeterminantMap hg ∘ₗ f.projectiveDeterminantMap hf :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

/-- The induced action of endomorphisms on the determinant line. -/
noncomputable def _root_.LinearMap.projectiveDeterminantMapMonoidHom :
    Module.End R P →* Module.End R (projectiveDeterminant R P) where
  toFun f := f.projectiveDeterminantMap rfl
  map_one' := LinearMap.projectiveDeterminantMap_id
  map_mul' g f := LinearMap.projectiveDeterminantMap_comp g f rfl rfl

@[simp]
theorem _root_.LinearMap.projectiveDeterminantMapMonoidHom_apply (f : Module.End R P) :
    LinearMap.projectiveDeterminantMapMonoidHom f = f.projectiveDeterminantMap rfl :=
  (rfl)

/-- The isomorphism of determinants `det P ≃ det Q` induced by an isomorphism `P ≃ Q`, the
restriction of the map of exterior algebras. -/
noncomputable def _root_.LinearEquiv.projectiveDeterminantCongr (f : P ≃ₗ[R] Q) :
    projectiveDeterminant R P ≃ₗ[R] projectiveDeterminant R Q :=
  .ofLinearMap (f.toLinearMap.projectiveDeterminantMap (rankAtStalk_eq_of_equiv f))
    (f.symm.toLinearMap.projectiveDeterminantMap (rankAtStalk_eq_of_equiv f.symm))
    (by rw [← LinearMap.projectiveDeterminantMap_comp]; simp)
    (by rw [← LinearMap.projectiveDeterminantMap_comp]; simp)

@[simp]
theorem _root_.LinearEquiv.projectiveDeterminantCongr_toLinearMap (f : P ≃ₗ[R] Q) :
    f.projectiveDeterminantCongr.toLinearMap =
      f.toLinearMap.projectiveDeterminantMap (rankAtStalk_eq_of_equiv f) :=
  (rfl)

@[simp]
theorem _root_.LinearEquiv.coe_projectiveDeterminantCongr_apply (f : P ≃ₗ[R] Q)
    (x : projectiveDeterminant R P) :
    (f.projectiveDeterminantCongr x : ExteriorAlgebra R Q) =
      ExteriorAlgebra.map (f : P →ₗ[R] Q) x :=
  (rfl)

/-- On the image of `⋀ⁿ P` in the determinant, the isomorphism induced by `f` is the `n`th exterior
power of `f`. -/
@[simp]
theorem _root_.LinearEquiv.projectiveDeterminantCongr_ofExteriorPower (f : P ≃ₗ[R] Q) (n : ℕ)
    (x : ⋀[R]^n P) :
    f.projectiveDeterminantCongr (projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n (exteriorPower.map n f.toLinearMap x) :=
  f.toLinearMap.projectiveDeterminantMap_ofExteriorPower (rankAtStalk_eq_of_equiv f) n x

@[simp]
theorem _root_.LinearEquiv.projectiveDeterminantCongr_refl :
    (LinearEquiv.refl R P).projectiveDeterminantCongr = LinearEquiv.refl R _ :=
  LinearEquiv.toLinearMap_injective LinearMap.projectiveDeterminantMap_id

@[simp]
theorem _root_.LinearEquiv.projectiveDeterminantCongr_symm (f : P ≃ₗ[R] Q) :
    f.projectiveDeterminantCongr.symm = f.symm.projectiveDeterminantCongr :=
  (rfl)

theorem _root_.LinearEquiv.projectiveDeterminantCongr_trans {Q' : Type*} [AddCommGroup Q']
    [Module R Q'] [Module.Finite R Q'] [Module.Projective R Q'] (f : P ≃ₗ[R] Q) (g : Q ≃ₗ[R] Q') :
    (f.trans g).projectiveDeterminantCongr =
      f.projectiveDeterminantCongr.trans g.projectiveDeterminantCongr :=
  LinearEquiv.toLinearMap_injective (LinearMap.projectiveDeterminantMap_comp g.toLinearMap
    f.toLinearMap (rankAtStalk_eq_of_equiv g) (rankAtStalk_eq_of_equiv f))

end congr

/-! ### The determinant of the zero module -/

section Subsingleton

variable (R P) in
/-- The determinant of the zero module is the unit line `R`. -/
noncomputable def projectiveDeterminantEquivOfSubsingleton [Subsingleton P] :
    projectiveDeterminant R P ≃ₗ[R] R :=
  (Module.Basis.empty P : Module.Basis (Fin 0) R P).projectiveDeterminantEquiv

/-- Under `TauCeti.projectiveDeterminantEquivOfSubsingleton`, the scalar `r` corresponds to the
constant `r` of the exterior algebra. -/
@[simp]
theorem coe_projectiveDeterminantEquivOfSubsingleton_symm_apply [Subsingleton P] (r : R) :
    ((projectiveDeterminantEquivOfSubsingleton R P).symm r : ExteriorAlgebra R P) =
      algebraMap R _ r := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (ExteriorAlgebra R P)
    exact Subsingleton.elim _ _
  -- The top exterior vector of the empty basis is the empty product `1`.
  rw [projectiveDeterminantEquivOfSubsingleton,
    Module.Basis.coe_projectiveDeterminantEquiv_symm_apply,
    Module.Basis.exteriorPowerFinrankEquiv_symm_apply, Submodule.coe_smul,
    Module.Basis.coe_topVector_eq_ιMulti _ finrank_zero_of_subsingleton,
    ExteriorAlgebra.ιMulti_zero_apply, Algebra.algebraMap_eq_smul_one]

/-- Isomorphisms of zero modules induce the identity of `R` on the trivialised determinants. -/
@[simp]
theorem projectiveDeterminantEquivOfSubsingleton_projectiveDeterminantCongr {Q : Type*}
    [AddCommGroup Q] [Module R Q] [Subsingleton P] [Subsingleton Q] (f : P ≃ₗ[R] Q)
    (x : projectiveDeterminant R P) :
    projectiveDeterminantEquivOfSubsingleton R Q (f.projectiveDeterminantCongr x) =
      projectiveDeterminantEquivOfSubsingleton R P x := by
  obtain ⟨r, rfl⟩ := (projectiveDeterminantEquivOfSubsingleton R P).symm.surjective x
  rw [← LinearEquiv.eq_symm_apply, LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  simp

end Subsingleton

/-! ### Direct sums -/

section prod

/-- **The wedge product of determinants lies in the determinant**: for `a ∈ det P` and
`b ∈ det Q`, the product `a ∧ b` of their images in `⋀ (P × Q)` lies in `det (P × Q)`. -/
theorem map_inl_mul_map_inr_mem_projectiveDeterminant {a : ExteriorAlgebra R P}
    {b : ExteriorAlgebra R Q} (ha : a ∈ projectiveDeterminant R P)
    (hb : b ∈ projectiveDeterminant R Q) :
    ExteriorAlgebra.map (LinearMap.inl R P Q) a * ExteriorAlgebra.map (LinearMap.inr R P Q) b ∈
      projectiveDeterminant R (P × Q) := by
  -- Split `a` and `b` into their rank pieces; the piece `(eᵢ • a) ∧ (eⱼ • b)` lies in `⋀ⁱ⁺ʲ`
  -- over the locus where `P × Q` has rank `i + j`, and is killed by the other rank idempotents.
  rw [← sum_rankIdempotent_smul (P := P) (range_rankAtStalk_subset_toFinset R P) a,
    ← sum_rankIdempotent_smul (P := Q) (range_rankAtStalk_subset_toFinset R Q) b, map_sum, map_sum,
    Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hai := mem_projectiveDeterminant_iff.1 ha i
  have hbj := mem_projectiveDeterminant_iff.1 hb j
  set y := ExteriorAlgebra.map (LinearMap.inl R P Q) (rankIdempotent R P i • a) *
    ExteriorAlgebra.map (LinearMap.inr R P Q) (rankIdempotent R Q j • b)
  have hy : (rankIdempotent R P i * rankIdempotent R Q j) • y = y := by
    simp only [y, map_smul, smul_mul_smul_comm, smul_smul,
      ((isIdempotentElem_rankIdempotent (R := R) (P := P) i).mul
        (isIdempotentElem_rankIdempotent (R := R) (P := Q) j)).eq]
  have hyi : y ∈ ⋀[R]^(i + j) (P × Q) := by
    have := Submodule.coe_mem
      (exteriorPower.wedgeTensor R P Q i j (i + j) rfl (⟨_, hai⟩ ⊗ₜ ⟨_, hbj⟩))
    rwa [exteriorPower.coe_wedgeTensor_tmul] at this
  rw [mem_projectiveDeterminant_iff]
  intro k
  rw [← hy, smul_smul]
  obtain rfl | hk := eq_or_ne (i + j) k
  · rw [mul_comm, rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod, hy]
    exact hyi
  · rw [mul_comm, rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod_of_ne hk, zero_smul]
    exact zero_mem _

/-- The piece of an element of `⋀ˡ P` at a rank `i < l` of `P` vanishes: over the locus where `P`
has rank `i`, its exterior powers above `i` vanish. -/
theorem rankIdempotent_smul_eq_zero_of_lt {i l : ℕ} (h : i < l) {x : ExteriorAlgebra R P}
    (hx : x ∈ ⋀[R]^l P) : rankIdempotent R P i • x = 0 := by
  have he := isIdempotentElem_rankIdempotent (R := R) (P := P) i
  have : Subsingleton ↥(rankIdempotent R P i • (⊤ : Submodule R (⋀[R]^l P))) := by
    refine (rankAtStalk_eq_zero_iff_subsingleton (R := R)
      (M := ↥(rankIdempotent R P i • (⊤ : Submodule R (⋀[R]^l P))))).1 (funext fun p ↦ ?_)
    rw [rankAtStalk_smul_top he, exteriorPower.rankAtStalk_eq_choose]
    split_ifs with hp
    · rfl
    · rw [rankIdempotent_mem_iff, not_not] at hp
      rw [hp, Nat.choose_eq_zero_of_lt h]
      rfl
  have h0 := Subsingleton.elim (⟨rankIdempotent R P i • ⟨x, hx⟩,
    Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top⟩ :
      ↥(rankIdempotent R P i • (⊤ : Submodule R (⋀[R]^l P)))) 0
  simpa using congr((($h0 : ⋀[R]^l P) : ExteriorAlgebra R (P)))

/-- An element of the determinant of `P` is killed by the product with every vector of `P`: over
the locus where `P` has rank `n`, the product lies in `⋀ⁿ⁺¹ P = 0`. -/
theorem mul_ι_eq_zero_of_mem_projectiveDeterminant {a : ExteriorAlgebra R P}
    (ha : a ∈ projectiveDeterminant R P) (m : P) : a * ExteriorAlgebra.ι R m = 0 := by
  rw [← sum_rankIdempotent_smul (P := P) (range_rankAtStalk_subset_toFinset R P) (a * _)]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have h := SetLike.mul_mem_graded (mem_projectiveDeterminant_iff.1 ha n)
    (ExteriorAlgebra.ι_mem_exteriorPower_one m)
  -- `eₙ • (a ∧ m)` lies in `⋀ⁿ⁺¹ P`, whose piece at the rank `n` vanishes.
  rw [← (isIdempotentElem_rankIdempotent (R := R) (P := P) n).eq, mul_smul, ← smul_mul_assoc]
  exact rankIdempotent_smul_eq_zero_of_lt n.lt_succ_self h

/-- The wedge product `det P ⊗ det Q → ⋀ (P × Q)`, `a ⊗ b ↦ a ∧ b`. -/
private noncomputable def wedgeDet :
    projectiveDeterminant R P ⊗[R] projectiveDeterminant R Q →ₗ[R] ExteriorAlgebra R (P × Q) :=
  TensorProduct.lift <| (LinearMap.mul R (ExteriorAlgebra R (P × Q))).compl₁₂
    ((ExteriorAlgebra.map (LinearMap.inl R P Q)).toLinearMap ∘ₗ
      (projectiveDeterminant R P).subtype)
    ((ExteriorAlgebra.map (LinearMap.inr R P Q)).toLinearMap ∘ₗ
      (projectiveDeterminant R Q).subtype)

private theorem wedgeDet_tmul (a : projectiveDeterminant R P) (b : projectiveDeterminant R Q) :
    wedgeDet (a ⊗ₜ b) = ExteriorAlgebra.map (LinearMap.inl R P Q) (a : ExteriorAlgebra R P) *
      ExteriorAlgebra.map (LinearMap.inr R P Q) (b : ExteriorAlgebra R Q) := by
  simp [wedgeDet]

private theorem wedgeDet_mem (t : projectiveDeterminant R P ⊗[R] projectiveDeterminant R Q) :
    wedgeDet t ∈ projectiveDeterminant R (P × Q) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [wedgeDet_tmul]
    exact map_inl_mul_map_inr_mem_projectiveDeterminant a.property b.property
  | add t u ht hu => simpa only [map_add] using add_mem ht hu

/-- Over the locus where `P` has rank `i` and `Q` has rank `j`, the piece `(eᵢ eⱼ) • w` of every
`w ∈ ⋀ⁱ⁺ʲ (P × Q)` lies in the image of the wedge product `det P ⊗ det Q → ⋀ (P × Q)`: only the
summand `⋀ⁱ P ⊗ ⋀ʲ Q` of the exterior sum formula survives there. -/
private theorem rankIdempotent_mul_smul_mem_range_wedgeDet {i j : ℕ}
    {w : ExteriorAlgebra R (P × Q)} (hw : w ∈ ⋀[R]^(i + j) (P × Q)) :
    (rankIdempotent R P i * rankIdempotent R Q j) • w ∈
      LinearMap.range (wedgeDet (R := R) (P := P) (Q := Q)) := by
  classical
  set n := i + j
  -- Write `w` as a sum of wedge products through the exterior sum formula.
  have hw' : w = ∑ l : Fin (n + 1), ((exteriorPower.wedgeTensor R P Q l (n - l) n (by omega)
      (exteriorPower.prodEquivTensor R P Q n ⟨w, hw⟩ l) : ⋀[R]^n (P × Q)) :
        ExteriorAlgebra R (P × Q)) := by
    have := congr(((((exteriorPower.prodEquivTensor R P Q n).symm $(DirectSum.sum_univ_of
      (exteriorPower.prodEquivTensor R P Q n ⟨w, hw⟩)) : ⋀[R]^n (P × Q))) :
        ExteriorAlgebra R (P × Q)))
    simpa [map_sum, ← DirectSum.lof_eq_of R, exteriorPower.prodEquivTensor_symm_lof] using
      this.symm
  rw [hw', Finset.smul_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  induction exteriorPower.prodEquivTensor R P Q n ⟨w, hw⟩ l using TensorProduct.inductionOn with
  | add t u ht hu => simpa only [map_add, Submodule.coe_add, smul_add] using add_mem ht hu
  | tmul x y =>
    rw [exteriorPower.coe_wedgeTensor_tmul, ← smul_mul_smul_comm, ← map_smul, ← map_smul]
    rcases lt_trichotomy (l : ℕ) i with hl | hl | hl
    · -- Here `n - l > j`, so the piece of `y` at `j` vanishes.
      rw [rankIdempotent_smul_eq_zero_of_lt (by omega) y.property, map_zero, mul_zero]
      exact zero_mem _
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      have hx' : x ∈ ⋀[R]^i P := hl ▸ hx
      have hy' : y ∈ ⋀[R]^j Q := (by omega : n - l = j) ▸ hy
      exact ⟨⟨_, rankIdempotent_smul_mem_projectiveDeterminant hx'⟩ ⊗ₜ
        ⟨_, rankIdempotent_smul_mem_projectiveDeterminant hy'⟩, wedgeDet_tmul _ _⟩
    · -- Here `l > i`, so the piece of `x` at `i` vanishes.
      rw [rankIdempotent_smul_eq_zero_of_lt hl x.property, map_zero, zero_mul]
      exact zero_mem _

private theorem projectiveDeterminant_prod_le_range_wedgeDet :
    projectiveDeterminant R (P × Q) ≤ LinearMap.range (wedgeDet (R := R) (P := P) (Q := Q)) := by
  intro z hz
  rw [← sum_rankIdempotent_smul (P := P) (range_rankAtStalk_subset_toFinset R P) z]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← sum_rankIdempotent_smul (P := Q) (range_rankAtStalk_subset_toFinset R Q)
    (rankIdempotent R P i • z)]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [smul_smul, mul_comm, ← rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod, mul_smul]
  exact rankIdempotent_mul_smul_mem_range_wedgeDet (mem_projectiveDeterminant_iff.1 hz _)

variable (R P Q) in
/-- **The determinant of a direct sum**: the wedge product `a ⊗ b ↦ a ∧ b`, the factor from `P`
first, is an isomorphism `det P ⊗ det Q ≃ det (P × Q)`. -/
noncomputable def projectiveDeterminantProdEquiv :
    projectiveDeterminant R P ⊗[R] projectiveDeterminant R Q ≃ₗ[R]
      projectiveDeterminant R (P × Q) :=
  .ofBijective (LinearMap.codRestrict _ wedgeDet wedgeDet_mem) <|
    Module.Invertible.bijective_of_surjective fun z ↦
      have ⟨t, ht⟩ := projectiveDeterminant_prod_le_range_wedgeDet z.property
      ⟨t, Subtype.ext ht⟩

@[simp]
theorem coe_projectiveDeterminantProdEquiv_tmul (a : projectiveDeterminant R P)
    (b : projectiveDeterminant R Q) :
    (projectiveDeterminantProdEquiv R P Q (a ⊗ₜ b) : ExteriorAlgebra R (P × Q)) =
      ExteriorAlgebra.map (LinearMap.inl R P Q) (a : ExteriorAlgebra R P) *
        ExteriorAlgebra.map (LinearMap.inr R P Q) (b : ExteriorAlgebra R Q) :=
  wedgeDet_tmul a b

end prod

end TauCeti
