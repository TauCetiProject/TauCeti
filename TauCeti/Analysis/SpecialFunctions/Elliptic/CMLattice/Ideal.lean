/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.PicAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic

/-!
# CM lattices and ideal classes

Let `d` be a squarefree natural number, `ω = (1 + √-d) / 2` (`TauCeti.cmOmega d`), `K = ℚ(√-d)`,
`O` the order of discriminant `-d` of `K` (its ring of integers, as `d` is squarefree) and
`ι : K → ℂ` the complex embedding sending `√-d` to `i √d`. A fractional ideal `𝔞` of `O` gives the
lattice `ι(𝔞) ⊆ ℂ` (`TauCeti.QuadraticOrder.complexFractionalIdeal`). This file shows that the
lattices with complex multiplication by `ℤ[ω]`, among them the lattices of CM lattices
(`PeriodPair.IsCMLattice`), are exactly the complex multiples of the lattices `ι(𝔞)`, and sorts
them by the ideal class of `𝔞`.

* **Multiplier order.** For squarefree `d`, a lattice is stable under `ω` exactly when its
  multiplier order is `ℤ[ω] = complexOrder (-d)`
  (`PeriodPair.leftOrder_lattice_eq_complexOrder_iff`). For `d` with a square factor this fails:
  the lattice `ℤ[(1 + √-3) / 2]` is stable under `(1 + √-27) / 2` and has a larger multiplier
  order.
* **Classes.** `L` *lies in the class* `𝒞 ∈ Pic(O)` (`PeriodPair.IsInIdealClass`) if its lattice
  is `c ι(𝔞)` for some `c ∈ ℂˣ` and some invertible ideal `𝔞` with `[𝔞] = 𝒞`. Every lattice stable
  under `ω` lies in a class (`PeriodPair.exists_isInIdealClass`), so it is a complex multiple of an
  ideal lattice, and in only one (`PeriodPair.IsInIdealClass.unique`). The class of a lattice is
  its image under the dictionary `TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic`
  (`PeriodPair.isInIdealClass_iff_cmHomothetyClassEquivPic_eq`), two lattices in the same class
  are homothetic (`PeriodPair.IsInIdealClass.homothetic`), and multiplying by `ι(𝔟)` multiplies
  the class by `[𝔟]` (`PeriodPair.IsInIdealClass.mul`,
  `PeriodPair.IsInIdealClass.exists_lattice_eq_map_mulLeft_mul`).
* **CM lattices in every class.** For `d ≡ 3 mod 4`, every class contains a CM lattice
  (`PeriodPair.exists_isCMLattice_isInIdealClass`); the lattice `ι(𝔟) Λ` of an ideal times a
  lattice in a class is, up to a complex factor, the lattice of a CM lattice
  (`PeriodPair.IsInIdealClass.exists_isCMLattice_lattice_eq_map_mulLeft_mul`); and a CM lattice
  extends to a family of CM lattices indexed by the classes, one in each class
  (`PeriodPair.exists_forall_isCMLattice_isInIdealClass`).

These are the forms in which the theory of the theta functions of CM elliptic curves walks through
the class group, along chains of isogenies between CM lattices in the classes `𝒞, 𝔤𝒞, 𝔤²𝒞, …`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter II, §1.
* D. A. Cox, *Primes of the Form x² + ny²*, §10 and §11.
* The statements follow `New.CMLattice.exists_latticeModule_eq_scaledIdeal`,
  `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal`,
  `New.CMLattice.exists_latticeModule_eq_scaledIdeal_mul`, `New.CMLattice.IsInClass`,
  `New.CMLattice.exists_forall_isInClass` and `New.CMLattice.IsInClass.exists_eq_scaledIdeal_mul`
  in `Lib/CM/GoodReduction` of the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic PBC); the proofs
  here go through the dictionary between homothety classes of lattices and the Picard group.
-/

public section

noncomputable section

open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields TauCeti.BinaryQuadraticForm

namespace PeriodPair

variable {L L' : PeriodPair} {d : ℕ}

/-! ### The multiplier order of a lattice stable under `ω` -/

/-- For squarefree `d` the condition `-d ≡ 0, 1 mod 4` forces `d ≡ 3 mod 4`. -/
private theorem mod_four_eq_three_of_squarefree (hd : Squarefree d)
    (hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1) : d % 4 = 3 := by
  rcases hn with h | h
  · have h4 : 2 * 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    exact absurd (Nat.isUnit_iff.mp (hd 2 h4)) (by norm_num)
  · omega

/-- **The multiplier order of a CM lattice.** For squarefree `d`, a lattice is stable under
multiplication by `ω = (1 + √-d) / 2` exactly when its multiplier order is the order
`ℤ[ω] = complexOrder (-d)` of discriminant `-d`. -/
theorem leftOrder_lattice_eq_complexOrder_iff (hd : Squarefree d)
    (hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1) :
    L.lattice.leftOrder = complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn ↔
      ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice := by
  have hd3 := mod_four_eq_three_of_squarefree hd hn
  refine ⟨fun h ↦ Submodule.mem_leftOrder_iff.mp (h ▸ cmOmega_mem_complexOrder hd3 hn), ?_⟩
  intro hL
  -- Pass to a homothetic lattice `ℤ τ + ℤ`, whose multiplier order is read off a form.
  obtain ⟨c, τ, hc⟩ := L.exists_lattice_eq_smul_periodPair
  have hτ : L.lattice.leftOrder = τ.periodPair.lattice.leftOrder := by
    rw [hc, leftOrder_lattice_smul]
  have hle : complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn ≤
      τ.periodPair.lattice.leftOrder := hτ ▸ complexOrder_le_leftOrder_of_cmOmega_mul_mem hL hn
  have hne : τ.periodPair.lattice.leftOrder ≠ ⊥ := fun h ↦
    complexOrder_ne_bot (Int.neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)))
      hn (le_bot_iff.mp (h ▸ hle))
  obtain ⟨a, b, c', ha, hrel⟩ := UpperHalfPlane.leftOrder_lattice_periodPair_ne_bot_iff.mp hne
  let f₀ : BinaryQuadraticForm ℤ := ⟨a, b, c'⟩
  have hd₀ : f₀.discrim < 0 := discrim_neg_of_quadratic_upperHalfPlane ha.ne' hrel
  set m : ℕ := (-f₀.discrim).toNat
  have : NeZero m := ⟨by omega⟩
  let fp : posDef m := ⟨f₀, mem_posDef.mpr ⟨by omega, ha⟩⟩
  have hroot : τ = root fp := (eq_root_iff fp τ).mpr hrel
  have hord := leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart fp
  rw [← hroot] at hord
  rw [hord] at hle
  rw [hτ, hord, complexOrder_eq_iff]
  -- `ℤ[ω] ⊆ complexOrder D'` gives `-d = k² D'`, and `d` is squarefree.
  obtain ⟨k, hk⟩ := exists_eq_sq_mul_of_complexOrder_le hle
  have hu : IsUnit k := Int.squarefree_natCast.mpr hd k ⟨-(f₀.primPart.discrim), by
    linear_combination -hk⟩
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> linear_combination -hk

/-! ### The ideal class of a lattice -/

/-- `L` **lies in the ideal class** `𝒞` of the order `O` of discriminant `-d`: its lattice is a
complex multiple `c ι(𝔞)` of the lattice of an invertible ideal `𝔞` of `O` with class `𝒞`. -/
def IsInIdealClass [NeZero d] {hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} (L : PeriodPair)
    (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn)) : Prop :=
  ∃ (𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ),
    (numberFieldOrder (-d : ℤ) hn).mkPic 𝔞 = 𝒞 ∧
      L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
        (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
          (LinearMap.mulLeft ℤ (c : ℂ))

variable [NeZero d] {hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1}
  {𝒞 𝒞' : Pic (numberFieldOrder (-d : ℤ) hn)}

/-- Unfolding `PeriodPair.IsInIdealClass`. -/
theorem isInIdealClass_iff : L.IsInIdealClass 𝒞 ↔
    ∃ (𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ),
      (numberFieldOrder (-d : ℤ) hn).mkPic 𝔞 = 𝒞 ∧
        L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
          (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
            (LinearMap.mulLeft ℤ (c : ℂ)) :=
  Iff.rfl

/-- A complex multiple of the lattice of an invertible ideal `𝔞` lies in the class of `𝔞`. -/
theorem isInIdealClass_mkPic {𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    {c : ℂˣ}
    (h : L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
        (LinearMap.mulLeft ℤ (c : ℂ))) :
    L.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔞) :=
  ⟨𝔞, c, rfl, h⟩

/-- Lying in an ideal class is invariant under homothety. -/
theorem IsInIdealClass.of_homothetic (h : L.IsInIdealClass 𝒞) (hL : L.Homothetic L') :
    L'.IsInIdealClass 𝒞 := by
  obtain ⟨𝔞, c, h𝔞, hc⟩ := h
  obtain ⟨c', hc'⟩ := homothetic_def.mp hL
  refine ⟨𝔞, c' * c, h𝔞, ?_⟩
  rw [hc', lattice_smul, hc, ← Submodule.map_comp]
  congr 1
  ext z
  simp

/-- A lattice in an ideal class has multiplier order `complexOrder (-d)`. -/
theorem IsInIdealClass.leftOrder_eq (h : L.IsInIdealClass 𝒞) :
    L.lattice.leftOrder = complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn := by
  obtain ⟨𝔞, c, -, hc⟩ := h
  obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
  rw [hc, ← hL𝔞, ← lattice_smul, leftOrder_lattice_smul]
  exact leftOrder_lattice_eq_complexOrder_of_lattice_eq d hn hL𝔞

/-- A lattice in an ideal class is stable under `ω` when `d ≡ 3 mod 4`. -/
theorem IsInIdealClass.cmOmega_mul_mem (hd : d % 4 = 3) (h : L.IsInIdealClass 𝒞) :
    ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice :=
  Submodule.mem_leftOrder_iff.mp (h.leftOrder_eq ▸ cmOmega_mem_complexOrder hd hn)

/-- **The class of a lattice through the CM dictionary.** A lattice with multiplier order
`complexOrder (-d)` lies in the class `𝒞` exactly when the bijection
`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic` between homothety classes and the Picard
group sends its homothety class to `𝒞`. -/
theorem isInIdealClass_iff_cmHomothetyClassEquivPic_eq
    (hL : L.lattice.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn) :
    L.IsInIdealClass 𝒞 ↔ cmHomothetyClassEquivPic d hn
      ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ = 𝒞 := by
  constructor
  · rintro ⟨𝔞, c, rfl, hc⟩
    obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
    have hmk : PeriodPairHomothetyClass.mk L = PeriodPairHomothetyClass.mk L𝔞 := by
      rw [PeriodPairHomothetyClass.mk_eq_of_lattice_eq (L' := c • L𝔞)
        (by rw [hc, lattice_smul, hL𝔞]), PeriodPairHomothetyClass.mk_smul]
    refine Eq.trans ?_ (cmHomothetyClassEquivPic_mk_of_lattice_eq d hn hL𝔞)
    exact congrArg _ (Subtype.ext hmk)
  · intro h
    obtain ⟨𝔞, h𝔞⟩ := (numberFieldOrder (-d : ℤ) hn).mkPic_surjective 𝒞
    obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
    have hmk : PeriodPairHomothetyClass.mk L𝔞 = PeriodPairHomothetyClass.mk L :=
      congrArg Subtype.val ((cmHomothetyClassEquivPic d hn).injective
        ((cmHomothetyClassEquivPic_mk_of_lattice_eq d hn hL𝔞).trans (h𝔞.trans h.symm)))
    obtain ⟨c, hc⟩ := homothetic_def.mp (PeriodPairHomothetyClass.mk_eq_mk_iff.mp hmk)
    exact ⟨𝔞, c, h𝔞, by rw [hc, lattice_smul, hL𝔞]⟩

/-- **A CM lattice lies in an ideal class.** For squarefree `d`, a lattice stable under
`ω = (1 + √-d) / 2` lies in some ideal class of the order of discriminant `-d`: it is `c ι(𝔞)` for
some `c ∈ ℂˣ` and some invertible ideal `𝔞`. -/
theorem exists_isInIdealClass (hd : Squarefree d)
    (hL : ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) :
    ∃ 𝒞 : Pic (numberFieldOrder (-d : ℤ) hn), L.IsInIdealClass 𝒞 :=
  have hO := (leftOrder_lattice_eq_complexOrder_iff hd hn).mpr hL
  ⟨_, (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mpr rfl⟩

/-- A lattice lies in at most one ideal class. -/
theorem IsInIdealClass.unique (h : L.IsInIdealClass 𝒞) (h' : L.IsInIdealClass 𝒞') : 𝒞 = 𝒞' :=
  ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h).symm.trans
    ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h')

/-- Two lattices in the same ideal class are homothetic. -/
theorem IsInIdealClass.homothetic (h : L.IsInIdealClass 𝒞) (h' : L'.IsInIdealClass 𝒞) :
    L.Homothetic L' :=
  PeriodPairHomothetyClass.mk_eq_mk_iff.mp (congrArg Subtype.val
    ((cmHomothetyClassEquivPic d hn).injective
      (((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h).trans
        ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h'.leftOrder_eq).mp h').symm)))

/-- **Multiplying by an ideal multiplies the class.** If `L` lies in the class `𝒞` and the lattice
of `L'` is `ι(𝔟) Λ_L` for an invertible ideal `𝔟`, then `L'` lies in the class `[𝔟] 𝒞`. -/
theorem IsInIdealClass.mul (h : L.IsInIdealClass 𝒞)
    {𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    (hL' : L'.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice) :
    L'.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞) := by
  have hO := h.leftOrder_eq
  set x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn} :=
    ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hO⟩
  have hx := coe_smul_of_lattice_eq_mul d hn (x := x) rfl hL'
  have hO' : L'.lattice.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn := by
    rw [← PeriodPairHomothetyClass.leftOrder_mk, ← hx]
    exact ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 • x).property
  rw [isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO',
    show (⟨PeriodPairHomothetyClass.mk L', (PeriodPairHomothetyClass.leftOrder_mk L').trans hO'⟩ :
      {x : PeriodPairHomothetyClass // x.leftOrder =
        complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn}) =
      (numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 • x from Subtype.ext hx.symm,
    cmHomothetyClassEquivPic_apply,
    posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul,
    ← cmHomothetyClassEquivPic_apply, (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mp h]

/-- **Lattices in the classes `𝒞` and `[𝔟] 𝒞`.** If `L` lies in the class `𝒞` and `L'` in the class
`[𝔟] 𝒞`, then the lattice of `L'` is `c ι(𝔟) Λ_L` for some `c ∈ ℂˣ`. -/
theorem IsInIdealClass.exists_lattice_eq_map_mulLeft_mul (h : L.IsInIdealClass 𝒞)
    {𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    (h' : L'.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞)) :
    ∃ c : ℂˣ, L'.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice).map
        (LinearMap.mulLeft ℤ (c : ℂ)) := by
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal_mul d hn 𝔟 h.leftOrder_eq
  obtain ⟨c, hc⟩ := homothetic_def.mp ((h.mul hM).homothetic h')
  exact ⟨c, by rw [hc, lattice_smul, hM]⟩

/-! ### CM lattices in every class -/

/-- **Every ideal class contains a CM lattice**, for `d ≡ 3 mod 4`: the lattice `ι(𝔞)` of an ideal
in the class is stable under `ω` and has a normalised complex multiple. -/
theorem exists_isCMLattice_isInIdealClass (hd : d % 4 = 3)
    (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn)) :
    ∃ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ ∧ L.IsInIdealClass 𝒞 := by
  obtain ⟨𝔞, rfl⟩ := (numberFieldOrder (-d : ℤ) hn).mkPic_surjective 𝒞
  obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
  have h𝔞 : L𝔞.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔞) :=
    isInIdealClass_mkPic (c := 1) (by simp [hL𝔞])
  obtain ⟨c, t, a₁, hc⟩ := L𝔞.exists_isCMLattice_smul (h𝔞.cmOmega_mul_mem hd)
  exact ⟨c • L𝔞, t, a₁, hc, h𝔞.of_homothetic (homothetic_smul_right c L𝔞)⟩

/-- **The product of an ideal and a CM lattice.** For `d ≡ 3 mod 4`, if `L` lies in the class `𝒞`,
then for every invertible ideal `𝔟` there is a CM lattice in the class `[𝔟] 𝒞` whose lattice is
`c ι(𝔟) Λ_L` for some `c ∈ ℂˣ`. -/
theorem IsInIdealClass.exists_isCMLattice_lattice_eq_map_mulLeft_mul (hd : d % 4 = 3)
    (h : L.IsInIdealClass 𝒞) (𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) :
    ∃ (D : PeriodPair) (t a₁ : ℂ) (c : ℂˣ), D.IsCMLattice d t a₁ ∧
      D.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞) ∧
      D.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
        (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice).map
          (LinearMap.mulLeft ℤ (c : ℂ)) := by
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal_mul d hn 𝔟 h.leftOrder_eq
  have hMc := h.mul hM
  obtain ⟨c, t, a₁, hc⟩ := M.exists_isCMLattice_smul (hMc.cmOmega_mul_mem hd)
  exact ⟨c • M, t, a₁, c, hc, hMc.of_homothetic (homothetic_smul_right c M),
    by rw [lattice_smul, hM]⟩

/-- **A family of CM lattices indexed by the ideal classes.** A CM lattice `C = (L, t, a₁)` in the
class `𝒞₀` extends to a family `(D_𝒞)` of CM lattices, `D_𝒞` in the class `𝒞`, with `D_𝒞₀ = C`. -/
theorem exists_forall_isCMLattice_isInIdealClass {t a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) {𝒞₀ : Pic (numberFieldOrder (-d : ℤ) hn)}
    (h : L.IsInIdealClass 𝒞₀) :
    ∃ D : Pic (numberFieldOrder (-d : ℤ) hn) → PeriodPair × ℂ × ℂ,
      (∀ 𝒞, (D 𝒞).1.IsCMLattice d (D 𝒞).2.1 (D 𝒞).2.2 ∧ (D 𝒞).1.IsInIdealClass 𝒞) ∧
        D 𝒞₀ = (L, t, a₁) := by
  classical
  have hd := mod_four_eq_three_of_cmOmega_mul_mem fun _ hl ↦ hC.isCMPoint.cmOmega_mul_mem hl
  choose L' t' a₁' hL' using fun 𝒞 ↦ exists_isCMLattice_isInIdealClass (hn := hn) hd 𝒞
  refine ⟨Function.update (fun 𝒞 ↦ (L' 𝒞, t' 𝒞, a₁' 𝒞)) 𝒞₀ (L, t, a₁), fun 𝒞 ↦ ?_,
    Function.update_self ..⟩
  rcases eq_or_ne 𝒞 𝒞₀ with rfl | h𝒞
  · rw [Function.update_self]
    exact ⟨hC, h⟩
  · rw [Function.update_of_ne h𝒞]
    exact hL' 𝒞

end PeriodPair
