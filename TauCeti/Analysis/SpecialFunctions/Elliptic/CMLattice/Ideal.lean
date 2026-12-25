/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.PicAction

/-!
# CM lattices and ideal classes

Let `d > 0` be a natural number with `-d ≡ 0, 1 mod 4`, `ω = (1 + √-d) / 2`
(`TauCeti.cmOmega d`), `K = ℚ(√-d)`, `O` the order of discriminant `-d` of `K` and
`ι : K → ℂ` the complex embedding sending `√-d` to `i √d`. An invertible fractional ideal `𝔞`
of `O` gives the lattice `ι(𝔞) ⊆ ℂ` (`TauCeti.QuadraticOrder.complexFractionalIdeal`). This
file shows that the lattices whose multiplier order is exactly `O` are the complex multiples of
the lattices `ι(𝔞)` of invertible ideals, and sorts them by the ideal class of `𝔞`. For
squarefree `d` with `d ≡ 3 mod 4` these include every lattice stable under `ω`, in particular
the lattices of CM lattices (`PeriodPair.IsCMLattice`); for `d ≡ 3 mod 4` with a square factor
a lattice stable under `ω` can have a larger multiplier order, and then it lies in no class.

* **Classes.** `L` *lies in the class* `𝒞 ∈ Pic(O)` (`PeriodPair.IsInIdealClass`) if its
  lattice is `c ι(𝔞)` for some `c ∈ ℂˣ` and some invertible ideal `𝔞` with `[𝔞] = 𝒞`. A lattice
  lies in some class exactly when its multiplier order is `O`
  (`PeriodPair.exists_isInIdealClass_iff_leftOrder_eq`). For squarefree `d` with `d ≡ 3 mod 4`,
  where `O = ℤ[ω]` is the ring of integers of `K`, every lattice stable under `ω` lies in a class
  (`PeriodPair.exists_isInIdealClass`, through the multiplier-order criterion
  `PeriodPair.leftOrder_lattice_eq_complexOrder_iff`). A lattice lies in only one class
  (`PeriodPair.IsInIdealClass.unique`). The class of a lattice is its image under the
  dictionary `TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic`
  (`PeriodPair.isInIdealClass_iff_cmHomothetyClassEquivPic_eq`), two lattices in the same class
  are homothetic (`PeriodPair.IsInIdealClass.homothetic`), and multiplying by `ι(𝔟)` for an
  invertible ideal `𝔟` multiplies the class by `[𝔟]` (`PeriodPair.IsInIdealClass.mul`,
  `PeriodPair.IsInIdealClass.exists_lattice_eq_map_mulLeft_mul`).
* **CM lattices in every class.** For `d ≡ 3 mod 4`, every class contains a CM lattice
  (`PeriodPair.exists_isCMLattice_isInIdealClass`); the lattice `ι(𝔟) Λ` of an invertible
  ideal times a lattice in a class is, up to a complex factor, the lattice of a CM lattice
  (`PeriodPair.IsInIdealClass.exists_isCMLattice_lattice_eq_map_mulLeft_mul`); and a CM
  lattice extends to a family of CM lattices indexed by the classes, one in each class
  (`PeriodPair.exists_forall_isCMLattice_isInIdealClass`).

These are the forms in which the theory of the theta functions of CM elliptic curves walks through
the class group, along chains of isogenies between CM lattices in the classes `𝒞, 𝔤𝒞, 𝔤²𝒞, …`.

The file also describes the ring of integers of a quadratic field of discriminant `-d`,
`d ≡ 3 mod 4`: its image under any complex embedding is `ℤ + ℤ ω`
(`TauCeti.exists_map_ringOfIntegers_eq_iff_cmOmega`).

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter II, §1.
* D. A. Cox, *Primes of the Form x² + ny²*, §10 and §11.
* The statements follow `New.CMLattice.exists_latticeModule_eq_scaledIdeal`,
  `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal`,
  `New.CMLattice.exists_latticeModule_eq_scaledIdeal_mul`, `New.CMLattice.IsInClass`,
  `New.CMLattice.exists_forall_isInClass` and `New.CMLattice.IsInClass.exists_eq_scaledIdeal_mul`
  in `grh/src/Lib/CM/GoodReduction.lean` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic PBC); the proofs
  here go through the dictionary between homothety classes of lattices and the Picard group.
-/

public section

noncomputable section

open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields TauCeti.BinaryQuadraticForm

/-! ### The ring of integers in the basis `(1, ω)` -/

/-- **The image of `𝓞 K` is `ℤ + ℤ ω`.** Under any complex embedding `φ` of a quadratic field `K`
of discriminant `-d` with `d ≡ 3 mod 4`, a complex number is the image of an algebraic integer
exactly when it is `m + n ω` for integers `m, n`, where `ω = (1 + √-d) / 2`. -/
theorem TauCeti.exists_map_ringOfIntegers_eq_iff_cmOmega {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K = -(d : ℤ)) (hd : d % 4 = 3)
    (φ : K →+* ℂ) (z : ℂ) :
    (∃ x : NumberField.RingOfIntegers K, φ x = z) ↔ ∃ m n : ℤ, z = m + n * cmOmega d := by
  have hτ : (cmPoint (NumberField.discr K) (by omega) : ℂ) = cmOmega d + 1 := by
    rw [coe_cmPoint_of_emod_four_eq_one _ (by omega), cmOmega_def, hD]
    push_cast
    rw [neg_neg]
    ring
  rw [exists_map_ringOfIntegers_eq_iff hK (by omega) φ z, hτ]
  constructor
  · rintro ⟨n, m, rfl⟩
    exact ⟨m + n, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m - n, by push_cast; ring⟩

namespace PeriodPair

variable {L L' : PeriodPair} {d : ℕ}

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
  rw [hc', lattice_smul, hc, ← Submodule.map_comp, ← LinearMap.mulLeft_mul, Units.val_mul]

/-- Lying in an ideal class is invariant under rescaling by a complex unit. -/
@[simp] theorem isInIdealClass_smul_iff {c : ℂˣ} : (c • L).IsInIdealClass 𝒞 ↔ L.IsInIdealClass 𝒞 :=
  ⟨fun h ↦ h.of_homothetic (homothetic_smul_left c L),
    fun h ↦ h.of_homothetic (homothetic_smul_right c L)⟩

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
  Submodule.mem_leftOrder_iff.mp (h.leftOrder_eq ▸ cmOmega_mem_complexOrder hd)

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
    obtain ⟨𝔞, c, h𝔞, hc⟩ := exists_lattice_eq_map_mulLeft_complexFractionalIdeal d hn hL
    exact ⟨𝔞, c, h𝔞.symm.trans h, hc⟩

/-- **The lattices in some ideal class.** A lattice lies in some ideal class of the order `O` of
discriminant `-d` exactly when its multiplier order is `O = complexOrder (-d)`. -/
theorem exists_isInIdealClass_iff_leftOrder_eq :
    (∃ 𝒞 : Pic (numberFieldOrder (-d : ℤ) hn), L.IsInIdealClass 𝒞) ↔
      L.lattice.leftOrder = complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn :=
  ⟨fun ⟨_, h⟩ ↦ h.leftOrder_eq,
    fun hO ↦ ⟨_, (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mpr rfl⟩⟩

omit [NeZero d] in
/-- **A CM lattice lies in an ideal class.** For squarefree `d`, a lattice stable under
`ω = (1 + √-d) / 2` lies in some ideal class of the order of discriminant `-d` (here `d ≡ 3 mod 4`
is forced by the stability under `ω`): it is `c ι(𝔞)` for some `c ∈ ℂˣ` and some invertible ideal
`𝔞`. -/
theorem exists_isInIdealClass (hd : Squarefree d)
    (hL : ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    ∃ 𝒞 : Pic (numberFieldOrder (-d : ℤ)
        (Or.inr (by have := mod_four_eq_three_of_cmOmega_mul_mem hL; omega))),
      L.IsInIdealClass 𝒞 :=
  haveI : NeZero d := ⟨hd.ne_zero⟩
  exists_isInIdealClass_iff_leftOrder_eq.mpr ((leftOrder_lattice_eq_complexOrder_iff hd _).mpr hL)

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
  -- The homothety class of `L'` is `[𝔟] • x`.
  have hx' : (⟨PeriodPairHomothetyClass.mk L',
      (PeriodPairHomothetyClass.leftOrder_mk L').trans hO'⟩ :
        {x : PeriodPairHomothetyClass // x.leftOrder =
          complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn}) =
      (numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 • x := Subtype.ext hx.symm
  have h𝒞 := (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mp h
  rw [cmHomothetyClassEquivPic_apply] at h𝒞
  rw [isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO', hx', cmHomothetyClassEquivPic_apply,
    posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul, h𝒞]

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

/-- **Every ideal class contains a CM lattice**: for `d ≡ 3 mod 4`, every class `𝒞` in the Picard
group of the order of discriminant `-d` contains a period pair satisfying `IsCMLattice d t a₁` for
some `t` and `a₁`. -/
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
  obtain ⟨D, t, a₁, hD, hD𝒞⟩ :=
    exists_isCMLattice_isInIdealClass hd ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞)
  obtain ⟨c, hc⟩ := h.exists_lattice_eq_map_mulLeft_mul hD𝒞
  exact ⟨D, t, a₁, c, hD, hD𝒞, hc⟩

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
  refine ⟨Function.update (fun 𝒞 ↦ (L' 𝒞, t' 𝒞, a₁' 𝒞)) 𝒞₀ (L, t, a₁), ?_,
    Function.update_self ..⟩
  exact (Function.forall_update_iff _ (p := fun (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn))
    (D : PeriodPair × ℂ × ℂ) ↦ D.1.IsCMLattice d D.2.1 D.2.2 ∧ D.1.IsInIdealClass 𝒞)).mpr
      ⟨⟨hC, h⟩, fun 𝒞 _ ↦ hL' 𝒞⟩

end PeriodPair
