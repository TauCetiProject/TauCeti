/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup

/-!
# The module of Haar measures with values in a ring

Let `G` be a topological group and `A` a semiring. The `A`-valued Haar measures on `G`
(`TauCeti.HaarMeasureWithValues A G`) add and rescale volume by volume, so they form an `A`-module
`Haar(G, A)` (`TauCeti.HaarMeasureWithValues.instModule`). When `G` has a compact open subgroup
`U₀` of pro-order invertible in `A`, a Haar measure is determined by its volume of `U₀`, and every
value is attained, by a multiple of the measure normalised on `U₀`. So `Haar(G, A)` is free of
rank one, with basis the normalised measure.

Right translation `(g • μ)(K) = μ(K g)` carries left-invariant volumes to left-invariant volumes,
because left and right translations of compact open sets commute. For values in any `R`-module
`M`, it makes `Haar(G, M)` an `R`-linear representation of `G`
(`TauCeti.HaarMeasureWithValues.rightTranslation`). As `Haar(G, A)` is free of
rank one, `G` acts through a character `χ_G : G →* Aˣ`
(`TauCeti.HaarMeasureWithValues.rightTranslationCharacter`): `χ_G(g)` is the normalised volume of
`U₀ g`, that is of the conjugate `g⁻¹ U₀ g`, and equals `[g⁻¹ U₀ g : g⁻¹ U₀ g ∩ U₀]` times the
inverse of `[U₀ : g⁻¹ U₀ g ∩ U₀]`. So `χ_G` is the inverse of the modular character of `G`, and it
is trivial on `U₀`.

The module `Haar(G, A)` and its dual are the coefficients through which Haar measures enter the
exceptional operations on the classifying stack of a locally profinite group: the exceptional
pullback of the coefficient ring along the point of the classifying stack is `Haar(G, A)` with this
action of `G`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.volumeEquiv`: for a compact open subgroup `U₀` of invertible
  pro-order, the isomorphism `Haar(G, A) ≃ A`, `μ ↦ μ(U₀)`.
* `TauCeti.HaarMeasureWithValues.basisNormalized`: the basis of `Haar(G, A)` consisting of the
  normalised measure.
* `TauCeti.HaarMeasureWithValues.rightTranslation`: the representation `(g • μ)(K) = μ(K g)` of
  `G` on `Haar(G, M)` for any `R`-module `M`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter`: the character `χ_G` by which `G`
  acts on `Haar(G, A)`.

## Main results

* `TauCeti.HaarMeasureWithValues.free_of_hasUnitProOrder`,
  `TauCeti.HaarMeasureWithValues.finrank_eq_one`: `Haar(G, A)` is free of rank one.
* `TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_smul`: right translation by `g`
  multiplies every Haar measure by `χ_G(g)`.
* `TauCeti.HaarMeasureWithValues.apply_op_smul`: `μ(K g) = χ_G(g) μ(K)` for every compact open `K`.
* `TauCeti.HaarMeasureWithValues.rightTranslation_apply_of_mem`: right translation by an element of
  a compact open subgroup preserves every Haar measure.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_apply_of_mem`: `χ_G` is trivial on every
  compact open subgroup, also when its pro-order is not invertible.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_apply_of_mem_commutator`,
  `TauCeti.HaarMeasureWithValues.rightTranslation_apply_of_mem_commutator`: `χ_G` is trivial on the
  commutator subgroup, whose elements therefore preserve every Haar measure.
* `TauCeti.HaarMeasureWithValues.isSmoothCharacter_rightTranslationCharacter`: `χ_G` is smooth.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq`: `χ_G` does not depend on `U₀`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_apply_eq_zpow`: if conjugation by `g`
  has modulus `q ^ k`, for a natural number `q` whose image in `A` is a unit `u`, then
  `χ_G(g) = u ^ (-k)`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq_one`: if all conjugations have modulus
  `1`, then `χ_G` is trivial.
* `TauCeti.HaarMeasureWithValues.coe_rightTranslationCharacter_apply_eq_relIndex`: the index
  formula for `χ_G(g)`.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Examples 4.2.2 and 4.2.4, for the module of Haar measures with its
  right translation action as the exceptional pullback along the point of a classifying stack.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §3.1, for Haar
  measures on locally profinite groups and their uniqueness.
-/

public section

open TopologicalSpace MulOpposite
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {R A G : Type*} [Group G] [TopologicalSpace G]

/-! ### Free of rank one -/

section Free

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}

variable (A) in
/-- For a compact open subgroup `U₀` of pro-order invertible in `A`, the isomorphism
`Haar(G, A) ≃ A` sending a Haar measure to its volume of `U₀`. Its inverse sends `a` to `a` times
the measure normalised on `U₀`. -/
noncomputable def volumeEquiv (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    HaarMeasureWithValues A G ≃ₗ[A] A where
  toFun μ := μ (U₀.toCompactOpens hU₀)
  map_add' _ _ := by simp [CompactOpensAddContent.add_apply]
  map_smul' _ _ := by simp [CompactOpensAddContent.smul_apply]
  invFun a := a • normalized A U₀ hU₀ h
  left_inv μ := ext_of_apply_toCompactOpens_eq hU₀ h <| by simp [mul_one]
  right_inv a := by simp

variable (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

@[simp]
theorem volumeEquiv_apply (μ : HaarMeasureWithValues A G) :
    volumeEquiv A hU₀ h μ = μ (U₀.toCompactOpens hU₀) :=
  (rfl)

@[simp]
theorem volumeEquiv_symm_apply (a : A) :
    (volumeEquiv A hU₀ h).symm a = a • normalized A U₀ hU₀ h :=
  (rfl)

/-- Every `A`-valued Haar measure is its volume of `U₀` times the measure normalised on `U₀`. -/
theorem eq_smul_normalized (μ : HaarMeasureWithValues A G) :
    μ = μ (U₀.toCompactOpens hU₀) • normalized A U₀ hU₀ h :=
  ((volumeEquiv A hU₀ h).symm_apply_apply μ).symm

variable (A) in
/-- The basis of the module of `A`-valued Haar measures consisting of the measure normalised on a
compact open subgroup `U₀` of invertible pro-order. -/
noncomputable def basisNormalized (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) :
    Module.Basis Unit A (HaarMeasureWithValues A G) :=
  (Module.Basis.singleton Unit A).map (volumeEquiv A hU₀ h).symm

@[simp]
theorem basisNormalized_apply (i : Unit) : basisNormalized A hU₀ h i = normalized A U₀ hU₀ h := by
  simp [basisNormalized]

/-- The coordinate of a Haar measure in the basis `basisNormalized` is its volume of `U₀`. -/
@[simp]
theorem basisNormalized_repr_apply (μ : HaarMeasureWithValues A G) (i : Unit) :
    (basisNormalized A hU₀ h).repr μ i = μ (U₀.toCompactOpens hU₀) := by
  simp [basisNormalized]

include hU₀ h in
/-- The module of `A`-valued Haar measures is free when `G` has a compact open subgroup of
pro-order invertible in `A`. -/
theorem free_of_hasUnitProOrder : Module.Free A (HaarMeasureWithValues A G) :=
  .of_basis (basisNormalized A hU₀ h)

include hU₀ h in
/-- The module of `A`-valued Haar measures has rank one when `G` has a compact open subgroup of
pro-order invertible in `A`. -/
theorem finrank_eq_one [StrongRankCondition A] :
    Module.finrank A (HaarMeasureWithValues A G) = 1 := by
  rw [Module.finrank_eq_card_basis (basisNormalized A hU₀ h), Fintype.card_unit]

end Free

/-! ### Right translation -/

section RightTranslation

variable [SeparatelyContinuousMul G]

/-- The right translate `K ↦ μ(K g)` of a Haar measure `μ`, again left invariant since left and
right translations commute. -/
private def rightTranslate [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G) :
    HaarMeasureWithValues A G where
  toFun K := μ (op g • K)
  map_bot' := by rw [CompactOpens.smul_bot, μ.apply_bot]
  map_sup' K L hKL := by
    rw [CompactOpens.smul_sup, μ.apply_sup]
    simpa [CompactOpens.coe_smul, Set.disjoint_smul_set] using hKL
  map_smul' h K := by rw [smul_comm, apply_smul]

private theorem rightTranslate_apply [AddCommMonoid A] (g : G) (μ : HaarMeasureWithValues A G)
    (K : CompactOpens G) : rightTranslate g μ K = μ (op g • K) :=
  (rfl)

variable [Semiring R] [AddCommMonoid A] [Module R A]

variable (R A G) in
/-- **Right translation** of Haar measures, `(g • μ)(K) = μ(K g)`: a representation of `G` on the
`R`-module of `A`-valued Haar measures, for any `R`-module `A`. -/
noncomputable def rightTranslation : Representation R G (HaarMeasureWithValues A G) where
  toFun g :=
    { toFun := rightTranslate g
      map_add' _ _ := ext fun _ ↦ by simp [rightTranslate_apply]
      map_smul' _ _ := ext fun _ ↦ by simp [rightTranslate_apply] }
  map_one' := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply]
  map_mul' g h := LinearMap.ext fun μ ↦ ext fun K ↦ by simp [rightTranslate_apply, mul_smul]

@[simp]
theorem rightTranslation_apply_apply (g : G) (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    rightTranslation R A G g μ K = μ (op g • K) :=
  (rfl)

/-- **Right translation by an element of a compact open subgroup preserves every Haar measure.** The
pro-order of the subgroup need not be invertible. -/
theorem rightTranslation_apply_of_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) {g : G} (hg : g ∈ U)
    (μ : HaarMeasureWithValues A G) : rightTranslation R A G g μ = μ := by
  ext K
  -- `K` is a union of left cosets of an open subgroup `N` normalized by `U`, so that `N g = g N`.
  obtain ⟨W, -, hKW⟩ := K.exists_openSubgroup_le_forall_mul_mem ⊤
  obtain ⟨N, hN, -, hconj⟩ := CompactOpenSubgroup.exists_le_conj_smul_eq ⟨U, hU⟩ W
  have hKN (k) (hk : k ∈ K) (n) (hn : n ∈ N.toOpenSubgroup) : k * n ∈ K := hKW k hk n (hN hn)
  have hcoset : op g • N.toOpenSubgroup.toCompactOpens N.isCompact =
      g • N.toOpenSubgroup.toCompactOpens N.isCompact := by
    have key := ContinuousAut.toCompactOpens_conj_smul_compactOpenSubgroup g N
    simp only [hconj g hg] at key
    simpa only [op_inv, smul_inv_smul] using congrArg (op g • ·) key
  rw [(rightTranslation R A G g μ).apply_eq_ncard_smul K _ N.isCompact hKN,
    μ.apply_eq_ncard_smul K _ N.isCompact hKN, rightTranslation_apply_apply, hcoset, apply_smul]

end RightTranslation

/-! ### The character of right translation -/

section Character

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- Right translation by `g` multiplies every Haar measure by the normalised volume of `U₀ g`. -/
private theorem rightTranslation_eq_normalized_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A A G g μ = normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) • μ :=
  ext_of_apply_toCompactOpens_eq hU₀ h <| by
    rw [rightTranslation_apply_apply, toCompactOpensAddContent_smul,
      CompactOpensAddContent.smul_apply, smul_eq_mul, μ.apply_eq_normalized_mul hU₀ h]

variable (A) in
/-- The **character of right translation** `χ_G : G →* Aˣ`: right translation by `g` multiplies
every `A`-valued Haar measure by `χ_G(g)` (`rightTranslation_apply_eq_smul`). It is computed as the
volume of `U₀ g` for the measure normalised on a compact open subgroup `U₀` of invertible pro-order,
and does not depend on that choice (`rightTranslationCharacter_eq`). -/
noncomputable def rightTranslationCharacter : G →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun g := normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀)
      map_one' := by simp
      map_mul' g g' := by
        have key := congr($(rightTranslation_eq_normalized_smul hU₀ h (g * g')
          (normalized A U₀ hU₀ h)) (U₀.toCompactOpens hU₀))
        rw [map_mul, mul_apply_eq_comp, rightTranslation_eq_normalized_smul hU₀ h g,
          rightTranslation_eq_normalized_smul hU₀ h g'] at key
        simpa using key.symm }

@[simp]
theorem coe_rightTranslationCharacter_apply (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      normalized A U₀ hU₀ h (op g • U₀.toCompactOpens hU₀) :=
  (rfl)

/-- **Right translation acts through a character**: `(g • μ)(K) = μ(K g)` defines the Haar measure
`χ_G(g) • μ`. -/
theorem rightTranslation_apply_eq_smul (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation A A G g μ = (rightTranslationCharacter A hU₀ h g : A) • μ :=
  rightTranslation_eq_normalized_smul hU₀ h g μ

/-- Translating a compact open set on the right by `g` multiplies its volume by `χ_G(g)`. -/
theorem apply_op_smul (g : G) (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    μ (op g • K) = rightTranslationCharacter A hU₀ h g * μ K := by
  rw [← rightTranslation_apply_apply (R := A), rightTranslation_apply_eq_smul hU₀ h,
    toCompactOpensAddContent_smul, CompactOpensAddContent.smul_apply, smul_eq_mul]

/-- The character of right translation does not depend on the compact open subgroup of invertible
pro-order used to compute it. -/
theorem rightTranslationCharacter_eq {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    (h₁ : HasUnitProOrder A U₁) :
    rightTranslationCharacter A hU₀ h = rightTranslationCharacter A hU₁ h₁ := by
  ext g
  have key := congr($(rightTranslation_apply_eq_smul hU₀ h g (normalized A U₁ hU₁ h₁))
    (U₁.toCompactOpens hU₁))
  rw [rightTranslation_apply_eq_smul hU₁ h₁ g] at key
  simpa using key.symm

/-- The character of right translation is trivial on every compact open subgroup `U₁`. The pro-order
of `U₁` need not be invertible. -/
theorem rightTranslationCharacter_apply_of_mem {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    {g : G} (hg : g ∈ U₁) : rightTranslationCharacter A hU₀ h g = 1 :=
  Units.ext <| by
    rw [coe_rightTranslationCharacter_apply, ← rightTranslation_apply_apply (R := A),
      rightTranslation_apply_of_mem hU₁ hg, normalized_apply_self, Units.val_one]

/-- The character of right translation is smooth: it is trivial on the open subgroup `U₀`. -/
theorem isSmoothCharacter_rightTranslationCharacter :
    IsSmoothCharacter (rightTranslationCharacter A hU₀ h) :=
  isSmoothCharacter_iff.2 <| Subgroup.isOpen_of_openSubgroup (U := U₀) _ fun _ hg ↦
    MonoidHom.mem_ker.2 (rightTranslationCharacter_apply_of_mem hU₀ h hU₀ hg)

/-- **Index formula for the character of right translation.** For the conjugate
`U = g⁻¹ U₀ g`, `χ_G(g) = [U : U ∩ U₀] * [U₀ : U ∩ U₀]⁻¹`, the inverse of the modular character
`[g U₀ g⁻¹ : g U₀ g⁻¹ ∩ U₀] * [U₀ : g U₀ g⁻¹ ∩ U₀]⁻¹` at `g`. -/
theorem coe_rightTranslationCharacter_apply_eq_relIndex (g : G) :
    (rightTranslationCharacter A hU₀ h g : A) =
      ((U₀ : Subgroup G).relIndex (ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)) : A) *
        Ring.inverse
          ((ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)).relIndex (U₀ : Subgroup G) : A) := by
  -- The coset `U₀ g` is the left translate `g • V` of the conjugate `V = g⁻¹ U₀ g`.
  set V : Subgroup G := ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)
  have hVo : IsOpen (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact U₀.isOpen.smul _
  have hVc : IsCompact (V : Set G) := by
    rw [Subgroup.coe_pointwise_smul]
    exact hU₀.smul _
  let U : OpenSubgroup G := ⟨V, hVo⟩
  have hcoset : op g • U₀.toCompactOpens hU₀ = g • U.toCompactOpens hVc := by
    refine CompactOpens.ext (Set.ext fun x ↦ ?_)
    simp only [CompactOpens.coe_smul, OpenSubgroup.coe_toCompactOpens,
      Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]
    -- Membership in `U` is membership in the conjugate subgroup `V`.
    refine Iff.trans ?_ (Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      (a := ConjAct.toConjAct g⁻¹) (S := (U₀ : Subgroup G)) (x := g⁻¹ • x)).symm
    simp [ConjAct.smul_def, mul_assoc]
  rw [coe_rightTranslationCharacter_apply, hcoset, apply_smul,
    normalized_apply_toCompactOpens]

/-- The character of right translation is trivial on the commutator subgroup, also when `A` is not
commutative. -/
theorem rightTranslationCharacter_apply_of_mem_commutator {g : G} (hg : g ∈ commutator G) :
    rightTranslationCharacter A hU₀ h g = 1 := by
  refine MonoidHom.mem_ker.1 (Subgroup.commutator_le.2 (fun x _ y _ ↦ ?_) hg)
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute,
    ← Commute.units_val_iff]
  -- By the index formula the values are quotients of natural numbers, hence central.
  rw [coe_rightTranslationCharacter_apply_eq_relIndex]
  exact (Nat.cast_commute _ _).mul_left (Nat.commute_cast _ _).ringInverse_right.symm

include hU₀ h in
/-- **Products of commutators preserve the Haar measures** under right translation: `μ(K g) = μ(K)`
for `g` in the commutator subgroup. -/
theorem rightTranslation_apply_of_mem_commutator {g : G} (hg : g ∈ commutator G)
    (μ : HaarMeasureWithValues A G) : rightTranslation A A G g μ = μ := by
  rw [rightTranslation_apply_eq_smul hU₀ h,
    rightTranslationCharacter_apply_of_mem_commutator hU₀ h hg, Units.val_one, one_smul]

end Character

section Modulus

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [Semiring A]
  {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- **The character of right translation in terms of the modulus of conjugation.** If conjugation by
`g` has modulus `q ^ k` and `u` is a unit of `A` with `u = q`, then `χ_G(g) = u ^ (-k)`. -/
theorem rightTranslationCharacter_apply_eq_zpow {q : ℕ} {u : Aˣ} (hu : (u : A) = q) {g : G}
    {k : ℤ} (hk : ContinuousAut.modulus G (ContinuousAut.conj g) = (q : ℚ≥0) ^ k) :
    rightTranslationCharacter A hU₀ h g = u ^ (-k) := by
  -- If `q = 0`, the unit `u` is `0`, so `A` is trivial.
  obtain rfl | hq := eq_or_ne q 0
  · have : Subsingleton A := subsingleton_of_zero_eq_one <| (isUnit_zero_iff.1 <| by
      simpa [hu] using u.isUnit)
    exact Subsingleton.elim _ _
  let U : CompactOpenSubgroup G := ⟨U₀, hU₀⟩
  let V : OpenSubgroup G := (ContinuousAut.conj g⁻¹ • U).toOpenSubgroup
  have hV : (V : Subgroup G) = ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G) :=
    ContinuousAut.conj_smul_compactOpenSubgroup_toSubgroup g⁻¹ U
  have hmap : (U₀ : Subgroup G).map (ContinuousAut.conj g⁻¹).toMulEquiv.toMonoidHom = V :=
    (ContinuousAut.smul_compactOpenSubgroup_toSubgroup (ContinuousAut.conj g⁻¹) U).symm
  -- The numerator and the denominator of the index formula have the ratio `q ^ (-k)`.
  have hab : ((U₀ : Subgroup G).relIndex V : ℚ≥0) =
      (q : ℚ≥0) ^ (-k) * (V : Subgroup G).relIndex U₀ := by
    have hne : ((V : Subgroup G).relIndex U₀ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2
      (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact V.isOpen hU₀)
    have hratio := ContinuousAut.modulus_apply_eq_indexRatio (ContinuousAut.conj g⁻¹) U₀.isOpen hU₀
    rw [hmap, map_inv, map_inv, hk, ← zpow_neg, Subgroup.indexRatio_def] at hratio
    exact ((eq_div_iff hne).1 hratio).symm
  refine Units.ext ?_
  rw [coe_rightTranslationCharacter_apply_eq_relIndex, ← hV]
  suffices ((U₀ : Subgroup G).relIndex V : A) =
      (u ^ (-k) : Aˣ) * ((V : Subgroup G).relIndex U₀ : A) by
    rw [this, Ring.mul_inverse_cancel_right _ _ (h.isUnit_relIndex_openSubgroup hU₀ V)]
  obtain ⟨n, hn | hn⟩ := (-k).eq_nat_or_neg
  · rw [hn, zpow_natCast] at hab
    have key : (U₀ : Subgroup G).relIndex V = q ^ n * (V : Subgroup G).relIndex U₀ :=
      mod_cast hab
    simp [hn, key, hu]
  · rw [hn, zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (by positivity)] at hab
    have key : q ^ n * (U₀ : Subgroup G).relIndex V = (V : Subgroup G).relIndex U₀ :=
      mod_cast hab
    rw [hn, zpow_neg, Units.eq_inv_mul_iff_mul_eq]
    simp [← key, hu]

/-- If every conjugation of `G` has modulus `1`, the character of right translation is trivial:
right translations preserve the Haar measures with values in `A`. -/
theorem rightTranslationCharacter_eq_one
    (hG : ∀ g : G, ContinuousAut.modulus G (ContinuousAut.conj g) = 1) :
    rightTranslationCharacter A hU₀ h = 1 :=
  MonoidHom.ext fun g ↦ by
    rw [rightTranslationCharacter_apply_eq_zpow hU₀ h (q := 1) (u := 1) (k := 0)
      (by simp) (by simp [hG]), neg_zero, zpow_zero, one_apply]

end Modulus

end TauCeti.HaarMeasureWithValues
