/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
public import TauCeti.NumberTheory.ModularForms.Newforms.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Sum

/-!
# Good Hecke eigenforms and newforms, as bundled forms

A **good Hecke eigenform** of level `Γ₁(N)` and weight `k` is a nonzero cusp form with a
nebentypus `χ` that is a simultaneous eigenvector of the `Γ₀(N)` Hecke ring acting on
`cuspFormCharSpace k χ` (`heckeRingHomCuspCharSpace`), at every index coprime to the level.
A **newform** is a good Hecke eigenform lying in the new subspace and normalised by `a₁ = 1`:
Miyake's *primitive form* (§4.6). Both are bundled here as structures extending `CuspForm`, so
that the character, the eigenvalue system and the analytic invariants travel with the form.

## Design

* Eigen-ness is demanded only at indices coprime to `N`, and the eigenvalues are stored only
  there: `eigenvalue n hn` takes the coprimality proof `hn` as an argument, and `isEigen n hn`
  is its characteristic equation, `heckeTCompositeGamma0 N n` acting on the form by
  `eigenvalue n hn`. No value and no eigencondition is packaged at an index not coprime to
  `N`; the ring element exists there, but its action on a good eigenform is not part of this
  notion (and is not a claim about `U_n`).
* A good eigenform is determined by its underlying cusp form: the character by
  `eq_of_mem_cuspFormCharSpace_of_ne_zero`, the eigenvalues by cancelling the nonzero form in
  the eigenvector equations (`EigenformAwayFromLevel.ext`).
* That a newform is an eigenvector of every `T_n` is a theorem (Atkin–Lehner–Li; Miyake
  Theorem 4.6.13), not a field, and so is the comparison of the ring eigenvalues with the
  classical operator `heckeTCuspNat`; neither is proved here.

## Main definitions

* `HeckeRing.GL2.EigenformAwayFromLevel`: the bundled good Hecke eigenform, with its
  eigenvalue system `EigenformAwayFromLevel.eigenvalue` at the indices coprime to the level.
* `HeckeRing.GL2.Newform`: the bundled newform.
* `HeckeRing.GL2.Newform.dirichletLift`: its nebentypus as a zero-extended Dirichlet character.

## Main results

* `HeckeRing.GL2.EigenformAwayFromLevel.ext`, `HeckeRing.GL2.Newform.ext`: the bundled data is
  determined by the underlying cusp form.
* `HeckeRing.GL2.Newform.qExpansion_coeff_one`: the normalisation `a₁ = 1` as a simp lemma.
* `HeckeRing.GL2.Newform.qExpansion_coeff_one_sum_toCuspForm`: so the first coefficient of a
  finite sum of newforms is the number of summands.
* `HeckeRing.GL2.Newform.injective_qExpansion_coeff_pnat`: a newform is determined by its
  Fourier coefficients `aₙ`, `n ≥ 1`.

## Provenance

Follows the shapes of `structure Eigenform` and `structure Newform` of the AINTLIB
`LeanModularForms` project (`LeanModularForms/HeckeRIngs/GL2/Newforms/{Basic,MainLemma}.lean`,
Chris Birkbeck, commit `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), with these
differences: the structure is named for the qualified notion, nonzeroness is a field, the
character space is the cusp-form one, and the eigenvalues are stored at the good indices only
rather than as a total function with unconstrained values at the bad ones. The source's
classical eigenvalue `Eigenform.eigenvalue` (which in its convention carries a diamond factor
`χ(n)`) is not reproduced.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.8.
* [T. Miyake, *Modular forms*][miyake1989], §4.6.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GLn TauCeti

open scoped MatrixGroups ModularForm HeckeCosetModule

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **A good Hecke eigenform, bundled.** A nonzero cusp form of level `Γ₁(N)` with a nebentypus
`χ`, together with an eigenvalue system for the `Γ₀(N)` Hecke ring acting on
`cuspFormCharSpace k χ`: at every index `n` coprime to `N`, the ring element
`heckeTCompositeGamma0 N n` acts by the scalar `eigenvalue n hn`. Eigen-ness is demanded, and an
eigenvalue stored, only away from the level. -/
structure EigenformAwayFromLevel (N : ℕ) [NeZero N] (k : ℤ)
    extends CuspForm ((Gamma1 N).map (mapGL ℝ)) k where
  /-- The nebentypus character. -/
  χ : (ZMod N)ˣ →* ℂˣ
  /-- The form transforms under the diamond operators by `χ`. -/
  mem_charSpace : toCuspForm ∈ cuspFormCharSpace k χ
  /-- The eigenvalue at an index coprime to the level. -/
  eigenvalue : ∀ n : ℕ+, Nat.Coprime n.val N → ℂ
  /-- At an index `n` coprime to `N`, the Hecke ring element `heckeTCompositeGamma0 N n` acts on
  the form by `eigenvalue n hn`. -/
  isEigen : ∀ (n : ℕ+) (hn : Nat.Coprime n.val N),
    heckeRingHomCuspCharSpace (k := k) (χ := χ) (heckeTCompositeGamma0 N n.val)
        ⟨toCuspForm, mem_charSpace⟩
      = eigenvalue n hn • (⟨toCuspForm, mem_charSpace⟩ : cuspFormCharSpace k χ)
  /-- An eigenform is nonzero. -/
  ne_zero : toCuspForm ≠ 0

/-- **A newform**: a good Hecke eigenform lying in the new subspace and normalised by `a₁ = 1`
(Miyake's *primitive form*). That a newform is an eigenform for every `T_n` is a theorem, not
part of the definition. -/
structure Newform (N : ℕ) [NeZero N] (k : ℤ) extends EigenformAwayFromLevel N k where
  /-- The form lies in the new subspace `S_k(Γ₁(N))ⁿᵉʷ`. -/
  isNew : toCuspForm ∈ TauCeti.cuspFormsNew N k
  /-- The form is normalised: its first Fourier coefficient is `1`. -/
  isNorm : (qExpansion 1 toCuspForm).coeff 1 = 1

namespace EigenformAwayFromLevel

/-- **Extensionality**: two good Hecke eigenforms with the same underlying cusp form are equal.
The form determines its nebentypus, and the eigenvalues at good indices are read off the
eigenvector equations. -/
@[ext]
theorem ext {f g : EigenformAwayFromLevel N k} (h : f.toCuspForm = g.toCuspForm) : f = g := by
  obtain ⟨F, χf, memf, af, eigf, nzf⟩ := f
  obtain ⟨G, χg, memg, ag, eigg, nzg⟩ := g
  simp only at h
  subst h
  obtain rfl : χf = χg := eq_of_mem_cuspFormCharSpace_of_ne_zero memf memg nzf
  have hx : (⟨F, memf⟩ : cuspFormCharSpace k χf) ≠ 0 := fun hx ↦ nzf (congrArg Subtype.val hx)
  have hae : af = ag := funext fun n ↦ funext fun hn ↦
    smul_left_injective ℂ hx ((eigf n hn).symm.trans (eigg n hn))
  subst hae
  rfl

end EigenformAwayFromLevel

namespace Newform

/-- The nebentypus of a newform, extended by zero from units modulo `N` to a Dirichlet
character. This packages Mathlib's `MulChar.ofUnitHom` for formulas attached to the newform. -/
public noncomputable def dirichletLift (f : Newform N k) : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom f.χ

/-- The zero extension defining the Dirichlet character of a newform. -/
theorem dirichletLift_def (f : Newform N k) :
    f.dirichletLift = MulChar.ofUnitHom f.χ := (rfl)

/-- Restricting the zero-extended nebentypus to units recovers the character of the newform. -/
@[simp]
theorem dirichletLift_equivToUnitHom (f : Newform N k) :
    MulChar.equivToUnitHom f.dirichletLift = f.χ := by
  rw [dirichletLift_def]
  exact MulChar.equivToUnitHom.apply_symm_apply f.χ

/-- The zero-extended nebentypus, read on units through `MulChar.toUnitHom`, is the character of
the newform. -/
theorem dirichletLift_toUnitHom (f : Newform N k) : f.dirichletLift.toUnitHom = f.χ := by
  rw [MulChar.toUnitHom_eq, dirichletLift_equivToUnitHom]

/-- A factorization of the nebentypus on units lifts to a product of Dirichlet characters. -/
theorem dirichletLift_eq_changeLevel_mul_of_χ_eq_mul (f : Newform N k) {A B : ℕ}
    (hA : A ∣ N) (hB : B ∣ N) (ψ : (ZMod A)ˣ →* ℂˣ) (φ : (ZMod B)ˣ →* ℂˣ)
    (hχ : f.χ = ψ.comp (ZMod.unitsMap hA) * φ.comp (ZMod.unitsMap hB)) :
    f.dirichletLift = DirichletCharacter.changeLevel hA (MulChar.ofUnitHom ψ) *
      DirichletCharacter.changeLevel hB (MulChar.ofUnitHom φ) := by
  apply MulChar.mulEquivToUnitHom.injective
  simp only [map_mul, MulChar.mulEquivToUnitHom_apply, ← MulChar.toUnitHom_eq,
    dirichletLift_toUnitHom, DirichletCharacter.changeLevel_toUnitHom]
  simpa only [MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply] using hχ

/-- Raising the level of the zero-extended nebentypus along `N ∣ L` gives, on units, the character
of the newform composed with reduction modulo `N`. -/
theorem changeLevel_dirichletLift_toUnitHom {L : ℕ} (f : Newform N k) (h : N ∣ L) :
    (DirichletCharacter.changeLevel h f.dirichletLift).toUnitHom = f.χ.comp (ZMod.unitsMap h) := by
  rw [DirichletCharacter.changeLevel_toUnitHom, dirichletLift_toUnitHom]

/-- The zero-extended nebentypus vanishes at indices not coprime to the level. -/
@[simp]
theorem dirichletLift_apply_eq_zero (f : Newform N k) (n : ℕ) (hn : ¬ n.Coprime N) :
    f.dirichletLift n = 0 := by
  apply MulChar.map_nonunit
  simpa only [ZMod.isUnit_iff_coprime] using hn

/-- At an index coprime to the level, the zero-extended nebentypus takes the value of the
nebentypus at the corresponding unit. -/
theorem dirichletLift_apply_of_coprime (f : Newform N k) {n : ℕ} (hn : n.Coprime N) :
    f.dirichletLift n = f.χ (ZMod.unitOfCoprime n hn) := by
  rw [← ZMod.coe_unitOfCoprime n hn, dirichletLift_def, MulChar.ofUnitHom_coe]

/-- The zero-extended nebentypus of a newform of weight `k` has value `(-1)^k` at `-1`. -/
@[simp]
theorem dirichletLift_apply_neg_one (f : Newform N k) :
    f.dirichletLift (-1) = (-1 : ℂ) ^ k := by
  rw [← Units.val_one, ← Units.val_neg, dirichletLift_def, MulChar.ofUnitHom_coe]
  exact TauCeti.char_neg_one_of_mem_cuspFormCharSpace f.mem_charSpace f.ne_zero

/-- The constant Fourier coefficient of a newform vanishes by cuspidality. -/
@[simp]
theorem qExpansion_coeff_zero (f : Newform N k) : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N)

/-- The normalisation `a₁ = 1`, as a simp lemma. The eigenvector equation `isEigen` has no simp
form: its right-hand side depends on the coprimality proof, so no rewrite rule can produce it. -/
@[simp]
theorem qExpansion_coeff_one (f : Newform N k) : (qExpansion 1 f.toCuspForm).coeff 1 = 1 :=
  f.isNorm

/-- The first coefficient of a finite sum of newforms is the number of summands. -/
theorem qExpansion_coeff_one_sum_toCuspForm {ι : Type*} (s : Finset ι) (F : ι → Newform N k) :
    (qExpansion 1 ⇑(∑ i ∈ s, (F i).toCuspForm)).coeff 1 = s.card := by
  rw [CuspForm.qExpansion_coeff_sum one_pos (one_mem_strictPeriods_Gamma1_map N),
    Finset.sum_congr rfl fun i _ ↦ (F i).isNorm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Extensionality**: two newforms with the same underlying cusp form are equal. -/
@[ext]
theorem ext {f g : Newform N k} (h : f.toCuspForm = g.toCuspForm) : f = g := by
  obtain ⟨f, hfn, hf1⟩ := f
  obtain ⟨g, hgn, hg1⟩ := g
  have : f = g := EigenformAwayFromLevel.ext h
  subst this
  rfl

/-- A newform is determined by its Fourier coefficients `aₙ`, `n ≥ 1`, its constant term being
zero. -/
theorem injective_qExpansion_coeff_pnat :
    Function.Injective fun (g : Newform N k) (n : ℕ+) ↦ (qExpansion 1 g.toCuspForm).coeff n := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map N
  refine fun g h hgh ↦ Newform.ext <| CuspForm.qExpansion_injective one_pos h1
    (PowerSeries.ext fun m ↦ ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact congrFun hgh ⟨m, hm⟩

end Newform

end HeckeRing.GL2
