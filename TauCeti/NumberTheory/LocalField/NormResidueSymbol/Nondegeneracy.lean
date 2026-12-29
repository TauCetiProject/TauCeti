/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# Nondegeneracy and Kummer norm duality of the norm-residue symbol

Let `K` be a nonarchimedean local field containing the `n`-th roots of unity. By the symmetric norm
criterion of `TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg`
(`TauCeti.normResidueSymbol_eq_one_iff_mem_normGroup` and
`TauCeti.normResidueSymbol_eq_one_iff_mem_normGroup_of_pow_eq_left`), `(a, b) = 1` holds if and only
if `a ∈ N_{K(ⁿ√b)/K}(K(ⁿ√b)ˣ)` (equivalently `b ∈ N_{K(ⁿ√a)/K}(K(ⁿ√a)ˣ)`).

From the norm criterion follows **nondegeneracy** (`forall_normResidueSymbol_eq_one_iff_right`,
`forall_normResidueSymbol_eq_one_iff_left`), by Serre's radical norm-top argument
(`IsPrimitiveRoot.mem_powerSubgroup_of_normGroup_eq_top` in
`TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound`, shared with
`TauCeti.ClassFieldTheory.forall_localSymbol_kummerClass_eq_zero_iff` in
`TauCeti.NumberTheory.ClassFieldTheory.Local.HilbertPairing`): if `(a, b) = 1` for every `a ∈ Kˣ`,
then `N_{K(ⁿ√b)/K} = Kˣ`, so `[K(ⁿ√b) : K] = 1` and `b ∈ (Kˣ)ⁿ`; skew symmetry
(`TauCeti.normResidueSymbol_swap`) gives the symmetric statement in the first argument. Because `K`
contains a primitive `n`-th root of unity, `(n : K) ≠ 0`, so `Kˣ ⧸ (Kˣ)ⁿ` is finite of exponent
dividing `n`. Finite abelian group duality (`Mathlib.GroupTheory.FiniteAbelian.Duality`) then
upgrades injectivity of `normResidueSymbolPairing` to the **perfect pairing isomorphism**
`normResidueSymbolPairingEquiv : Kˣ ⧸ (Kˣ)ⁿ ≃* (Kˣ ⧸ (Kˣ)ⁿ →* rootsOfUnity n K)`. Nondegeneracy also
makes `b ↦ (ζ, b)` onto `μ_n(K)` when `ζ` generates the finite group `μ(K)` of all roots of unity of
`K`, since the class of `ζ` in `Kˣ ⧸ (Kˣ)ⁿ` has order `n`
(`IsPrimitiveRoot.normResidueSymbol_surjective`).

For a subgroup `B ≤ Kˣ`, its orthogonal complement `normResidueOrthogonal K n B` consists of those
`a ∈ Kˣ` with `(a, b) = 1` for all `b ∈ B` (equivalently `(b, a) = 1`). It is an open subgroup of
finite index `[Kˣ : B^⊥] = [B : B ∩ (Kˣ)ⁿ]`, and perfectness gives the double-orthogonal identity
`(B^⊥)^⊥ = B ⊔ (Kˣ)ⁿ` (`normResidueOrthogonal_normResidueOrthogonal`). Comparing `B^⊥` with the
Kummer field `K(B^{1/n})` (`TauCeti.kummerField`) proves **Fesenko–Vostokov's Kummer norm
theorem**: inside any separably closed extension `E` of `K`,

`N_{K(B^{1/n})/K}(K(B^{1/n})ˣ) = B^⊥`,

and consequently `N_{K((A^⊥)^{1/n})/K} = A` for every subgroup `A ≤ Kˣ` containing `(Kˣ)ⁿ`
(`normGroup_kummerField_normResidueOrthogonal_of_powerSubgroup_le`).

## Main definitions

* `TauCeti.normResidueSymbolPairingEquiv`: the canonical isomorphism
  `powerClassQuotient Kˣ n ≃* (powerClassQuotient Kˣ n →* rootsOfUnity n K)` induced by the
  norm-residue symbol.
* `TauCeti.normResidueOrthogonal K n B`: the orthogonal subgroup `{a ∈ Kˣ | ∀ b ∈ B, (a, b) = 1}`.

## Main results

* `TauCeti.forall_normResidueSymbol_eq_one_iff_right`,
  `TauCeti.forall_normResidueSymbol_eq_one_iff_left`: nondegeneracy in both arguments, showing the
  left and right kernels of `normResidueSymbol K n` are `powerSubgroup Kˣ n`.
* `TauCeti.normResidueSymbolPairing_bijective`, `TauCeti.normResidueSymbolPairing_flip_bijective`:
  `normResidueSymbolPairing` and its flip are bijective.
* `IsPrimitiveRoot.normResidueSymbol_surjective`: if `ζ` generates the finite group `μ(K)` of all
  roots of unity of `K`, then `b ↦ (ζ, b)` maps `Kˣ` onto `μ_n(K)`.
* `TauCeti.isOpen_normResidueOrthogonal`, `TauCeti.finiteIndex_normResidueOrthogonal`,
  `TauCeti.index_normResidueOrthogonal`: `B^⊥` is an open subgroup of finite index
  `[Kˣ : B^⊥] = [B : B ∩ (Kˣ)ⁿ]`.
* `TauCeti.normResidueOrthogonal_normResidueOrthogonal`,
  `TauCeti.normResidueOrthogonal_normResidueOrthogonal_of_powerSubgroup_le`: double-orthogonal
  duality `(B^⊥)^⊥ = B ⊔ (Kˣ)ⁿ`, hence `(A^⊥)^⊥ = A` when `(Kˣ)ⁿ ≤ A`.
* `TauCeti.exists_normResidueSymbol_eq_one_and_notMem_powerSubgroup`: for `n ≠ 1` and `c ∈ Kˣ` there
  is a `b ∈ Kˣ` with `(b, c) = 1` that is not an `n`-th power.
* `TauCeti.normGroup_kummerField_eq_normResidueOrthogonal`: `normGroup K (kummerField E n B) = B^⊥`
  when `E` is separably closed (or more generally whenever every `b ∈ B` has an `n`-th root in `E`,
  `TauCeti.normGroup_kummerField_eq_normResidueOrthogonal_of_forall_exists_pow_eq`).
* `TauCeti.normGroup_kummerField_normResidueOrthogonal_of_powerSubgroup_le`: for `(Kˣ)ⁿ ≤ A`, the
  Kummer extension `K((A^⊥)^{1/n})` has norm subgroup `A`.

## References

* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, 2nd ed., AMS Translations
  of Mathematical Monographs 121 (2002), Chapter IV, §5, (5.1) Proposition (6), Corollary, and
  (5.2) Theorem, pp. 144–145.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter III, §4, Theorem 4.4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, proof of Theorem 6.2.4,
  pp. 233–234.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV, §2.
-/

public section

noncomputable section

namespace TauCeti

open ClassFieldTheory _root_.IntermediateField

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-! ### Nondegeneracy and perfectness of the norm-residue pairing -/

/-- **Nondegeneracy of the norm-residue symbol in the radical argument.** An element `b ∈ Kˣ` pairs
to `1` on the right with every `a ∈ Kˣ` if and only if `b ∈ (Kˣ)ⁿ`. -/
theorem forall_normResidueSymbol_eq_one_iff_right (b : Kˣ) :
    (∀ a : Kˣ, normResidueSymbol K n a b = 1) ↔ b ∈ powerSubgroup Kˣ n := by
  refine ⟨fun h ↦ ?_, fun hb a ↦ normResidueSymbol_eq_one_of_mem_powerSubgroup_right a hb⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b)
    (NeZero.pos n)
  have hs' : AdjoinSimple.gen K s ^ n = algebraMap K K⟮s⟯ b := Subtype.ext (by simpa using hs)
  have hgen : K⟮AdjoinSimple.gen K s⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top s
  exact hζ.mem_powerSubgroup_of_normGroup_eq_top hs'
    (eq_top_iff.2 fun a _ ↦ (normResidueSymbol_eq_one_iff_mem_normGroup a b hs' hgen).1 (h a))

/-- **Nondegeneracy of the norm-residue symbol in the Artin argument.** An element `a ∈ Kˣ` pairs to
`1` on the left with every `b ∈ Kˣ` if and only if `a ∈ (Kˣ)ⁿ`. -/
theorem forall_normResidueSymbol_eq_one_iff_left (a : Kˣ) :
    (∀ b : Kˣ, normResidueSymbol K n a b = 1) ↔ a ∈ powerSubgroup Kˣ n := by
  simp_rw [normResidueSymbol_eq_one_comm a, forall_normResidueSymbol_eq_one_iff_right]

/-- `normResidueSymbolPairing` is injective on `Kˣ ⧸ (Kˣ)ⁿ`. -/
theorem normResidueSymbolPairing_injective :
    Function.Injective (normResidueSymbolPairing (K := K) (n := n)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := powerClassHom_surjective Kˣ n x
  rw [powerClassHom_apply, QuotientGroup.eq_one_iff, ← forall_normResidueSymbol_eq_one_iff_left]
  intro b
  simpa only [powerClassHom_apply, normResidueSymbolPairing_mk, one_apply] using
    DFunLike.congr_fun hx (QuotientGroup.mk b)

/-- **Perfectness of the norm-residue pairing.** The homomorphism
`normResidueSymbolPairing : Kˣ ⧸ (Kˣ)ⁿ →* (Kˣ ⧸ (Kˣ)ⁿ →* rootsOfUnity n K)` is bijective. -/
theorem normResidueSymbolPairing_bijective :
    Function.Bijective (normResidueSymbolPairing (K := K) (n := n)) := by
  -- Nondegeneracy gives injectivity, and finite abelian group duality bounds the character group
  -- cardinality by `#(Kˣ ⧸ (Kˣ)ⁿ)`.
  set P := powerClassQuotient Kˣ n
  have : HasEnoughRootsOfUnity K (Monoid.exponent P) :=
    HasEnoughRootsOfUnity.of_dvd K
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (powerClassQuotient_pow_eq_one n))
  have : Finite (P →* rootsOfUnity n K) := Finite.of_injective _ DFunLike.coe_injective
  refine normResidueSymbolPairing_injective.bijective_of_nat_card_le ?_
  exact (Nat.card_le_card_of_injective _
    (compHom_subtype_rootsOfUnity_bijective (powerClassQuotient_pow_eq_one n)).injective).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity P K).le

/-- The flipped pairing `(normResidueSymbolPairing).flip` is bijective on `Kˣ ⧸ (Kˣ)ⁿ`. -/
theorem normResidueSymbolPairing_flip_bijective :
    Function.Bijective (normResidueSymbolPairing (K := K) (n := n)).flip := by
  have h : ⇑(normResidueSymbolPairing (K := K) (n := n)).flip =
      Inv.inv ∘ ⇑(normResidueSymbolPairing (K := K) (n := n)) :=
    funext fun y ↦ MonoidHom.ext fun x ↦ normResidueSymbolPairing_swap y x
  exact h.symm ▸ inv_bijective.comp normResidueSymbolPairing_bijective

/-- The flipped pairing `(normResidueSymbolPairing).flip` is injective on `Kˣ ⧸ (Kˣ)ⁿ`. -/
theorem normResidueSymbolPairing_flip_injective :
    Function.Injective (normResidueSymbolPairing (K := K) (n := n)).flip :=
  normResidueSymbolPairing_flip_bijective.injective

variable (K n) in
/-- **The norm-residue perfect pairing equivalence** identifying `Kˣ ⧸ (Kˣ)ⁿ` with its Pontryagin
dual `Kˣ ⧸ (Kˣ)ⁿ →* rootsOfUnity n K`. -/
def normResidueSymbolPairingEquiv :
    powerClassQuotient Kˣ n ≃* (powerClassQuotient Kˣ n →* rootsOfUnity n K) :=
  MulEquiv.ofBijective (normResidueSymbolPairing (K := K) (n := n))
    normResidueSymbolPairing_bijective

@[simp]
theorem normResidueSymbolPairingEquiv_apply (x : powerClassQuotient Kˣ n) :
    normResidueSymbolPairingEquiv K n x = normResidueSymbolPairing x :=
  (rfl)

/-- Applying `normResidueSymbolPairing` to `(normResidueSymbolPairingEquiv K n).symm φ` recovers
`φ`. -/
@[simp]
theorem normResidueSymbolPairing_normResidueSymbolPairingEquiv_symm
    (φ : powerClassQuotient Kˣ n →* rootsOfUnity n K) :
    normResidueSymbolPairing ((normResidueSymbolPairingEquiv K n).symm φ) = φ :=
  (normResidueSymbolPairingEquiv K n).apply_symm_apply φ

/-- `(normResidueSymbolPairingEquiv K n).symm` is left-inverse to `normResidueSymbolPairing`. -/
@[simp]
theorem normResidueSymbolPairingEquiv_symm_normResidueSymbolPairing
    (x : powerClassQuotient Kˣ n) :
    (normResidueSymbolPairingEquiv K n).symm (normResidueSymbolPairing x) = x :=
  (normResidueSymbolPairingEquiv K n).symm_apply_apply x

/-! ### The symbol of a generator of the roots of unity -/

/-- **The symbol of a generator of `μ(K)` is onto.** If `ζ` generates the finite group `μ(K)` of
roots of unity of `K`, then `b ↦ (ζ, b)_{K, n}` maps `Kˣ` onto `μ_n(K)`. -/
theorem _root_.IsPrimitiveRoot.normResidueSymbol_surjective {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ (Nat.card (CommGroup.torsion Kˣ))) :
    Function.Surjective (normResidueSymbol K n ζ) := by
  let χ : Kˣ →* rootsOfUnity n K := .mk' (normResidueSymbol K n ζ) (normResidueSymbol_mul_right ζ)
  -- The order `m` of the image of `(ζ, -)` kills every value, so `ζ ^ m` is an `n`-th power by
  -- nondegeneracy; as `ζ` has order `n` modulo `n`-th powers, `n ∣ m`.
  have hpow : ζ ^ Nat.card χ.range ∈ powerSubgroup Kˣ n := by
    refine (forall_normResidueSymbol_eq_one_iff_left _).1 fun b ↦ ?_
    have h := congrArg Subtype.val (pow_card_eq_one' (G := χ.range) (x := ⟨χ b, b, rfl⟩))
    simpa [χ, normResidueSymbol_pow_left] using h
  obtain ⟨y, hy⟩ := (mem_powerSubgroup_iff n).1 hpow
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hdvd : n ∣ Nat.card χ.range := Int.natCast_dvd_natCast.1 <|
    hζ.natCast_dvd_of_pow_eq_zpow hξ.dvd_natCard_torsion_units (by rw [hy, zpow_natCast])
  have hcard : Nat.card χ.range = Nat.card (rootsOfUnity n K) := by
    have h := χ.range.card_subgroup_dvd_card
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity] at h ⊢
    exact Nat.dvd_antisymm h hdvd
  exact MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ hcard)

/-! ### Orthogonal subgroups under the norm-residue symbol -/

variable (K n) in
/-- The **orthogonal subgroup** `B^⊥ ≤ Kˣ` of `B ≤ Kˣ` under the degree-`n` norm-residue symbol:
the subgroup of elements `a ∈ Kˣ` satisfying `(a, b) = 1` for all `b ∈ B`. By skew symmetry this
coincides with `{a : Kˣ | ∀ b ∈ B, (b, a) = 1}` (`mem_normResidueOrthogonal_iff_right`). -/
def normResidueOrthogonal (B : Subgroup Kˣ) : Subgroup Kˣ where
  carrier := {a : Kˣ | ∀ b ∈ B, normResidueSymbol K n a b = 1}
  one_mem' _ _ := normResidueSymbol_one_left _
  mul_mem' ha hb b hbB := by rw [normResidueSymbol_mul_left, ha b hbB, hb b hbB, mul_one]
  inv_mem' ha b hbB := by rw [normResidueSymbol_inv_left, ha b hbB, inv_one]

@[simp]
theorem mem_normResidueOrthogonal_iff {B : Subgroup Kˣ} {a : Kˣ} :
    a ∈ normResidueOrthogonal K n B ↔ ∀ b ∈ B, normResidueSymbol K n a b = 1 :=
  (Iff.rfl)

/-- Membership in `normResidueOrthogonal K n B` read in the second argument via skew symmetry. -/
theorem mem_normResidueOrthogonal_iff_right {B : Subgroup Kˣ} {a : Kˣ} :
    a ∈ normResidueOrthogonal K n B ↔ ∀ b ∈ B, normResidueSymbol K n b a = 1 := by
  simp_rw [mem_normResidueOrthogonal_iff, normResidueSymbol_eq_one_comm a]

/-- Every orthogonal subgroup contains `(Kˣ)ⁿ`. -/
theorem powerSubgroup_le_normResidueOrthogonal (B : Subgroup Kˣ) :
    powerSubgroup Kˣ n ≤ normResidueOrthogonal K n B :=
  fun _ ha b _ ↦ normResidueSymbol_eq_one_of_mem_powerSubgroup_left ha b

/-- Every orthogonal subgroup `B^⊥ ≤ Kˣ` has finite index in `Kˣ`. -/
instance finiteIndex_normResidueOrthogonal (B : Subgroup Kˣ) :
    (normResidueOrthogonal K n B).FiniteIndex :=
  Subgroup.finiteIndex_of_le (powerSubgroup_le_normResidueOrthogonal B)

/-- Every orthogonal subgroup `B^⊥ ≤ Kˣ` is open in `Kˣ`. -/
theorem isOpen_normResidueOrthogonal (B : Subgroup Kˣ) :
    IsOpen (normResidueOrthogonal K n B : Set Kˣ) := by
  have hn : (n : K) ≠ 0 :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec.neZero'.out
  have hle : (powMonoidHom n : Kˣ →* Kˣ).range ≤ normResidueOrthogonal K n B := by
    rw [← powerSubgroup_eq_range_powMonoidHom]
    exact powerSubgroup_le_normResidueOrthogonal B
  exact Subgroup.isOpen_mono hle (isOpen_range_powMonoidHom hn)

/-- Every orthogonal subgroup `B^⊥ ≤ Kˣ` is closed in `Kˣ`. -/
theorem isClosed_normResidueOrthogonal (B : Subgroup Kˣ) :
    IsClosed (normResidueOrthogonal K n B : Set Kˣ) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_normResidueOrthogonal B)

/-- `normResidueOrthogonal K n` is antitone. -/
theorem normResidueOrthogonal_antitone : Antitone (normResidueOrthogonal K n) :=
  fun _ _ h _ ha b hb ↦ ha b (h hb)

/-- Galois connection symmetry for `normResidueOrthogonal`: `A ≤ B^⊥ ↔ B ≤ A^⊥`. -/
theorem le_normResidueOrthogonal_iff {A B : Subgroup Kˣ} :
    A ≤ normResidueOrthogonal K n B ↔ B ≤ normResidueOrthogonal K n A := by
  refine ⟨fun h b hb a ha ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · exact (normResidueSymbol_eq_one_comm a b).1 (h ha b hb)
  · exact (normResidueSymbol_eq_one_comm b a).1 (h hb a ha)

/-- Every subgroup lies in its double orthogonal. -/
theorem le_normResidueOrthogonal_normResidueOrthogonal (B : Subgroup Kˣ) :
    B ≤ normResidueOrthogonal K n (normResidueOrthogonal K n B) :=
  le_normResidueOrthogonal_iff.1 le_rfl

@[simp]
theorem normResidueOrthogonal_bot : normResidueOrthogonal K n ⊥ = ⊤ := by
  ext a
  simp

@[simp]
theorem normResidueOrthogonal_top : normResidueOrthogonal K n ⊤ = powerSubgroup Kˣ n := by
  ext a
  simp [forall_normResidueSymbol_eq_one_iff_left]

@[simp]
theorem normResidueOrthogonal_powerSubgroup :
    normResidueOrthogonal K n (powerSubgroup Kˣ n) = ⊤ :=
  eq_top_iff.2 fun a _ _ hb ↦ normResidueSymbol_eq_one_of_mem_powerSubgroup_right a hb

/-- The orthogonal complement of a join of subgroups is the meet of their orthogonal complements. -/
theorem normResidueOrthogonal_sup (A B : Subgroup Kˣ) :
    normResidueOrthogonal K n (A ⊔ B) =
      normResidueOrthogonal K n A ⊓ normResidueOrthogonal K n B :=
  le_antisymm
    (le_inf (normResidueOrthogonal_antitone le_sup_left)
      (normResidueOrthogonal_antitone le_sup_right))
    (le_normResidueOrthogonal_iff.2
      (sup_le (le_normResidueOrthogonal_iff.1 inf_le_left)
        (le_normResidueOrthogonal_iff.1 inf_le_right)))

@[simp]
theorem normResidueOrthogonal_sup_powerSubgroup (B : Subgroup Kˣ) :
    normResidueOrthogonal K n (B ⊔ powerSubgroup Kˣ n) = normResidueOrthogonal K n B := by
  rw [normResidueOrthogonal_sup, normResidueOrthogonal_powerSubgroup, inf_top_eq]

/-- **Double-orthogonal theorem for the norm-residue symbol.** For every subgroup `B ≤ Kˣ`,
`(B^⊥)^⊥ = B ⊔ (Kˣ)ⁿ`. -/
@[simp]
theorem normResidueOrthogonal_normResidueOrthogonal (B : Subgroup Kˣ) :
    normResidueOrthogonal K n (normResidueOrthogonal K n B) = B ⊔ powerSubgroup Kˣ n := by
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (le_normResidueOrthogonal_normResidueOrthogonal B)
      (powerSubgroup_le_normResidueOrthogonal _))
  set P := powerClassQuotient Kˣ n
  set π := powerClassHom Kˣ n
  have : HasEnoughRootsOfUnity K (Monoid.exponent P) :=
    HasEnoughRootsOfUnity.of_dvd K
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (powerClassQuotient_pow_eq_one n))
  rw [← ker_powerClassHom Kˣ n, ← Subgroup.comap_map_eq, Subgroup.mem_comap,
    ← CommGroup.forall_monoidHom_apply_eq_one_iff K (B.map π)]
  intro φ hφ
  obtain ⟨φ₀, rfl⟩ :=
    (compHom_subtype_rootsOfUnity_bijective (powerClassQuotient_pow_eq_one n)).surjective φ
  obtain ⟨c, hc⟩ := powerClassHom_surjective Kˣ n ((normResidueSymbolPairingEquiv K n).symm φ₀)
  have hcφ (u : Kˣ) : normResidueSymbol K n c u = φ₀ u := by
    rw [← normResidueSymbolPairing_mk, ← powerClassHom_apply, hc,
      normResidueSymbolPairing_normResidueSymbolPairingEquiv_symm]
  have hcB : c ∈ normResidueOrthogonal K n B :=
    mem_normResidueOrthogonal_iff.2 fun b hb ↦ by
      simpa [π, ← hcφ b] using hφ (π b) (Subgroup.mem_map_of_mem π hb)
  simp [← hcφ a, (normResidueSymbol_eq_one_comm a c).1 (ha c hcB)]

/-- For a subgroup `A ≤ Kˣ` containing `(Kˣ)ⁿ`, its double orthogonal under the norm-residue symbol
is `A` itself. -/
theorem normResidueOrthogonal_normResidueOrthogonal_of_powerSubgroup_le {A : Subgroup Kˣ}
    (hA : powerSubgroup Kˣ n ≤ A) :
    normResidueOrthogonal K n (normResidueOrthogonal K n A) = A := by
  rw [normResidueOrthogonal_normResidueOrthogonal, sup_eq_left.2 hA]

/-- Two subgroups of `Kˣ` have the same orthogonal complement under the norm-residue symbol if and
only if they generate the same subgroup modulo `(Kˣ)ⁿ`. -/
theorem normResidueOrthogonal_eq_iff {A B : Subgroup Kˣ} :
    normResidueOrthogonal K n A = normResidueOrthogonal K n B ↔
      A ⊔ powerSubgroup Kˣ n = B ⊔ powerSubgroup Kˣ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← normResidueOrthogonal_normResidueOrthogonal A, h,
      normResidueOrthogonal_normResidueOrthogonal]
  · rw [← normResidueOrthogonal_sup_powerSubgroup A, h, normResidueOrthogonal_sup_powerSubgroup]

/-- If `A ≤ Kˣ` contains `(Kˣ)ⁿ`, then `(A ⊓ B)^⊥ = A^⊥ ⊔ B^⊥` for every subgroup `B ≤ Kˣ`. -/
theorem normResidueOrthogonal_inf_of_powerSubgroup_le_left {A : Subgroup Kˣ}
    (hA : powerSubgroup Kˣ n ≤ A) (B : Subgroup Kˣ) :
    normResidueOrthogonal K n (A ⊓ B) =
      normResidueOrthogonal K n A ⊔ normResidueOrthogonal K n B := by
  have hmod : (A ⊓ B) ⊔ powerSubgroup Kˣ n = A ⊓ (B ⊔ powerSubgroup Kˣ n) := by
    rw [sup_comm, inf_comm A B, ← sup_inf_assoc_of_le B hA, sup_comm, inf_comm]
  rw [← normResidueOrthogonal_normResidueOrthogonal_of_powerSubgroup_le (le_trans
      (powerSubgroup_le_normResidueOrthogonal A) le_sup_left),
    normResidueOrthogonal_sup, normResidueOrthogonal_normResidueOrthogonal_of_powerSubgroup_le hA,
    normResidueOrthogonal_normResidueOrthogonal, ← hmod, normResidueOrthogonal_sup_powerSubgroup]

/-- If `B ≤ Kˣ` contains `(Kˣ)ⁿ`, then `(A ⊓ B)^⊥ = A^⊥ ⊔ B^⊥` for every subgroup `A ≤ Kˣ`. -/
theorem normResidueOrthogonal_inf_of_powerSubgroup_le_right (A : Subgroup Kˣ) {B : Subgroup Kˣ}
    (hB : powerSubgroup Kˣ n ≤ B) :
    normResidueOrthogonal K n (A ⊓ B) =
      normResidueOrthogonal K n A ⊔ normResidueOrthogonal K n B := by
  rw [inf_comm, normResidueOrthogonal_inf_of_powerSubgroup_le_left hB, sup_comm]

/-- For `n ≠ 1` and every `c ∈ Kˣ` there is a `b ∈ Kˣ` with `(b, c) = 1` that is not an `n`-th
power: the subgroup of all `b` with `(b, c) = 1` has index at most `n`, while `(Kˣ)ⁿ` has index at
least `n ^ 2`. -/
theorem exists_normResidueSymbol_eq_one_and_notMem_powerSubgroup (hn : n ≠ 1) (c : Kˣ) :
    ∃ b : Kˣ, normResidueSymbol K n b c = 1 ∧ b ∉ powerSubgroup Kˣ n := by
  have hcard : Nat.card (rootsOfUnity n K) = n := HasEnoughRootsOfUnity.natCard_rootsOfUnity K n
  have hK : (n : K) ≠ 0 :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec.neZero'.out
  let χ : Kˣ →* rootsOfUnity n K :=
    .mk' (normResidueSymbol K n · c) fun x y ↦ normResidueSymbol_mul_left x y c
  by_contra! hle
  have hker : χ.ker ≤ powerSubgroup Kˣ n := fun b hb ↦ hle b (by simpa [χ] using hb)
  have hχ : χ.ker.index ≤ n := by
    rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans_eq hcard
  have h := (Subgroup.index_antitone hker).trans hχ
  rw [powerSubgroup_eq_range_powMonoidHom, Subgroup.index_eq_card, card_powerClasses hK,
    hcard] at h
  have h2 : n * n ≤ n := (Nat.le_mul_of_pos_right _ (pow_pos Nat.card_pos _)).trans h
  have hn0 := NeZero.pos n
  have : 1 < n := by omega
  nlinarith

/-! ### The norm group of a Kummer extension -/

/-- In any field extension `E/K` and for any subgroup `B ≤ Kˣ`, every element orthogonal to `B`
under the norm-residue symbol is a norm from the Kummer field `K(B^{1/n}) ⊆ E`. -/
theorem normResidueOrthogonal_le_normGroup_kummerField (E : Type*) [Field E] [Algebra K E]
    (B : Subgroup Kˣ) :
    normResidueOrthogonal K n B ≤ normGroup K (kummerField E n B) := by
  set M := kummerField E n B
  intro a ha
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure K/K)) (artinMap K a)
  refine mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one K M ι σ hσ <|
    TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top
      adjoin_pow_eq_algebraMap_kummerField_eq_top fun y ⟨b, hb, hy⟩ ↦ by
        simp [ι.restrictNormalHom_apply_eq_algebraMap_normResidueSymbol_mul_of_pow_eq a b σ hσ hy,
          ha b hb]

/-- **The norm group of a Kummer extension, general root-existence form.** If every `b ∈ B` has an
`n`-th root in `E`, then the norm subgroup of `K(B^{1/n})/K` is the orthogonal subgroup `B^⊥`. -/
theorem normGroup_kummerField_eq_normResidueOrthogonal_of_forall_exists_pow_eq {E : Type*}
    [Field E] [Algebra K E] {B : Subgroup Kˣ}
    (hroots : ∀ b ∈ B, ∃ x : E, x ^ n = algebraMap K E b) :
    normGroup K (kummerField E n B) = normResidueOrthogonal K n B := by
  refine le_antisymm (fun a ha ↦ mem_normResidueOrthogonal_iff.2 fun b hb ↦ ?_)
    (normResidueOrthogonal_le_normGroup_kummerField E B)
  obtain ⟨y, hy⟩ := exists_pow_eq_kummerField hroots b hb
  exact (normResidueSymbol_eq_one_iff_mem_normGroup_adjoin a b hy).2
    (K⟮y⟯.val.normGroup_le_normGroup ha)

/-- **The norm group of a Kummer extension.** Inside any separably closed extension `E` of `K`, the
norm subgroup of the Kummer extension `K(B^{1/n})/K` equals `normResidueOrthogonal K n B`. -/
theorem normGroup_kummerField_eq_normResidueOrthogonal (E : Type*) [Field E] [Algebra K E]
    [IsSepClosed E] (B : Subgroup Kˣ) :
    normGroup K (kummerField E n B) = normResidueOrthogonal K n B := by
  have : NeZero (n : K) := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec.neZero'
  have : NeZero (n : E) := .nat_of_injective (algebraMap K E).injective
  exact normGroup_kummerField_eq_normResidueOrthogonal_of_forall_exists_pow_eq
    fun b _ ↦ IsSepClosed.exists_pow_nat_eq (algebraMap K E b) n

/-- **Kummer realization of norm subgroups (Fesenko–Vostokov, Theorem IV.5.2).** Inside any
separably closed extension `E` of `K` and for any subgroup `B ≤ Kˣ`, the Kummer field
`K((B^⊥)^{1/n})` has norm subgroup `B ⊔ (Kˣ)ⁿ`. -/
theorem normGroup_kummerField_normResidueOrthogonal (E : Type*) [Field E] [Algebra K E]
    [IsSepClosed E] (B : Subgroup Kˣ) :
    normGroup K (kummerField E n (normResidueOrthogonal K n B)) = B ⊔ powerSubgroup Kˣ n :=
  (normGroup_kummerField_eq_normResidueOrthogonal E (normResidueOrthogonal K n B)).trans
    (normResidueOrthogonal_normResidueOrthogonal B)

/-- **Kummer realization of a subgroup containing `(Kˣ)ⁿ` as a norm subgroup.** For any subgroup
`A ≤ Kˣ` with `(Kˣ)ⁿ ≤ A` and any separably closed extension `E` of `K`, the Kummer field
`K((A^⊥)^{1/n})` has norm subgroup `A`. -/
theorem normGroup_kummerField_normResidueOrthogonal_of_powerSubgroup_le (E : Type*) [Field E]
    [Algebra K E] [IsSepClosed E] {A : Subgroup Kˣ} (hA : powerSubgroup Kˣ n ≤ A) :
    normGroup K (kummerField E n (normResidueOrthogonal K n A)) = A :=
  (normGroup_kummerField_normResidueOrthogonal E A).trans (sup_eq_left.2 hA)

/-- The index of `B^⊥` in `Kˣ` equals the relative index `[B : B ∩ (Kˣ)ⁿ]`. -/
theorem index_normResidueOrthogonal (B : Subgroup Kˣ) :
    (normResidueOrthogonal K n B).index = (powerSubgroup Kˣ n).relIndex B := by
  have : NeZero (n : K) := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec.neZero'
  have : NeZero (n : SeparableClosure K) := .nat_of_injective (algebraMap K _).injective
  rw [← normGroup_kummerField_eq_normResidueOrthogonal (SeparableClosure K) B,
    index_normGroup_of_isMulCommutative, powerSubgroup_eq_range_powMonoidHom,
    finrank_kummerField fun b _ ↦ IsSepClosed.exists_pow_nat_eq _ n]

end TauCeti
