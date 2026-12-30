/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.InformationTheory.Coding.Quantum.Stabilizer.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The symplectic image of a stabilizer group

Every element of a stabilizer group `G` on qubits indexed by a finite type `ι` is a phase
multiple `c • X(a) Z(b)` of a unique Pauli operator `X(a) Z(b)`. The set of labels `(a, b)` that
arise forms a `ZMod 2`-subspace `G.symplecticImage` of `(ι → ZMod 2) × (ι → ZMod 2)`, which is
isotropic for the binary symplectic form `TauCeti.symplecticForm` and has the same cardinality
as `G`. Thus `|G| = 2 ^ dim (G.symplecticImage)`, `dim (G.symplecticImage) ≤ |ι|`, and
`dim (G.stabilizerCode) * 2 ^ dim (G.symplecticImage) = 2 ^ |ι|`.

Conversely, every isotropic subspace `V ≤ TauCeti.symplecticForm.orthogonal V` is the symplectic
image of a stabilizer group (`TauCeti.exists_isStabilizerGroup_of_le_orthogonal`), obtained by
inductively adjoining the Hermitian Pauli involutions `TauCeti.pauliHermUnit` of a basis of `V`.
The shared single-generator extension lemmas
`Subgroup.IsStabilizerGroup.isStabilizerGroup_sup_zpowers` and
`Subgroup.IsStabilizerGroup.symplecticImage_sup_zpowers` also drive the detection criterion.

## Main definitions

* `Subgroup.symplecticImage`: the `ZMod 2`-subspace of Pauli labels arising from `G`.
* `Subgroup.IsSymplecticImage`: the predicate that `V` is the symplectic image of `G`.

## Main results

* `Subgroup.IsStabilizerGroup.mem_orthogonal_symplecticImage_iff`: a label lies in the symplectic
  orthogonal of `G.symplecticImage` exactly when its Pauli operator commutes with every element
  of `G`.
* `Subgroup.IsStabilizerGroup.symplecticImage_le_orthogonal`: the symplectic image of a stabilizer
  group is isotropic.
* `Subgroup.IsStabilizerGroup.natCard_eq_two_pow_finrank_symplecticImage`:
  `Nat.card G = 2 ^ dim (G.symplecticImage)`.
* `Subgroup.IsStabilizerGroup.finrank_symplecticImage_le_card`:
  `dim (G.symplecticImage) ≤ Fintype.card ι`.
* `Subgroup.IsStabilizerGroup.isStabilizerGroup_sup_zpowers`: adjoining a commuting Pauli
  involution whose label lies outside `G.symplecticImage` yields a stabilizer group.
* `TauCeti.exists_isStabilizerGroup_of_le_orthogonal`: every isotropic subspace is the symplectic
  image of a stabilizer group.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2, Theorem 1;
  arXiv:quant-ph/9608006.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3, Theorem 5;
  arXiv:0904.2557.
-/

public section

open Matrix Module

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ne_zero_of_unit_eq_smul_pauliOp
    {g : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c : ℂ} {a b : ι → ZMod 2}
    (hg : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b) : c ≠ 0 := by
  rintro rfl
  have h0 : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 0 := by rw [hg, zero_smul]
  have hmul : (g.val * (g⁻¹).val : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h0, Matrix.zero_mul] at hmul
  have h1 : (0 : ℂ) = 1 := by simpa using congrFun (congrFun hmul 0) 0
  exact zero_ne_one h1

private theorem I_pow_val_pow_four (p : ZMod 2) : (Complex.I ^ p.val) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

private theorem mem_sup_zpowers_of_commute_of_mul_self
    {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    {u x : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}
    (hcomm : ∀ g ∈ G, Commute g u) (hu2 : u * u = 1) :
    x ∈ G ⊔ Subgroup.zpowers u ↔ x ∈ G ∨ ∃ g ∈ G, x = g * u := by
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu2
  let K : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ :=
    { carrier := {y | y ∈ G ∨ ∃ g ∈ G, y = g * u}
      one_mem' := Or.inl G.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨g, hg, rfl⟩) (hb | ⟨h, hh, rfl⟩)
        · exact Or.inl (G.mul_mem ha hb)
        · exact Or.inr ⟨a * h, G.mul_mem ha hh, by rw [mul_assoc]⟩
        · exact Or.inr ⟨g * b, G.mul_mem hg hb, by
            rw [mul_assoc, (hcomm b hb).symm.eq, ← mul_assoc]⟩
        · refine Or.inl ?_
          have heq : g * u * (h * u) = g * h := by
            calc
              g * u * (h * u) = g * (u * h) * u := by group
              _ = g * (h * u) * u := by rw [(hcomm h hh).symm.eq]
              _ = g * h * (u * u) := by group
              _ = g * h := by rw [hu2, mul_one]
          exact heq ▸ G.mul_mem hg hh
      inv_mem' := by
        rintro a (ha | ⟨g, hg, rfl⟩)
        · exact Or.inl (G.inv_mem ha)
        · refine Or.inr ⟨g⁻¹, G.inv_mem hg, ?_⟩
          rw [_root_.mul_inv_rev, huinv, ((hcomm g hg).inv_left).symm.eq] }
  have hle : G ⊔ Subgroup.zpowers u ≤ K :=
    sup_le (fun _ hg ↦ Or.inl hg)
      (Subgroup.zpowers_le.mpr (Or.inr ⟨1, G.one_mem, by simp⟩))
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro (hx | ⟨g, hg, rfl⟩)
  · exact Subgroup.mem_sup_left hx
  · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers u))

end Helpers

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}

/-- The **symplectic image** of a subgroup `G` of invertible operators: the `ZMod 2`-subspace of
Pauli labels `(a, b)` for which some nonzero scalar multiple of `X(a) Z(b)` belongs to `G`. -/
def symplecticImage (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
    Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) where
  carrier := {v | ∃ g ∈ G, ∃ c : ℂ,
    (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2}
  zero_mem' := ⟨1, G.one_mem, 1, by simp⟩
  add_mem' := by
    rintro u v ⟨g, hg, c, hgc⟩ ⟨h, hh, d, hhd⟩
    refine ⟨g * h, G.mul_mem hg hh, c * d * (-1 : ℂ) ^ (u.2 ⬝ᵥ v.1).val, ?_⟩
    rw [Units.val_mul, hgc, hhd, smul_mul_smul_comm, TauCeti.pauliOp_mul_pauliOp, smul_smul]
    rfl
  smul_mem' := by
    rintro r v hv
    rcases r.eq_zero_or_eq_one with rfl | rfl
    · simp only [zero_smul]
      exact ⟨1, G.one_mem, 1, by simp⟩
    · simpa using hv

/-- Membership in `G.symplecticImage`. -/
@[simp]
theorem mem_symplecticImage {v : (ι → ZMod 2) × (ι → ZMod 2)} :
    v ∈ G.symplecticImage ↔ ∃ g ∈ G, ∃ c : ℂ,
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2 :=
  Iff.rfl

/-- The symplectic image of the trivial subgroup is `⊥`. -/
@[simp]
theorem symplecticImage_bot :
    (⊥ : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ).symplecticImage = ⊥ := by
  ext v
  simp only [mem_symplecticImage, mem_bot, Submodule.mem_bot]
  constructor
  · rintro ⟨_, rfl, c, hc⟩
    have heq : (1 : ℂ) • TauCeti.pauliOp 0 0 = c • TauCeti.pauliOp v.1 v.2 := by
      simpa using hc
    obtain ⟨-, ha, hb⟩ := (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff one_ne_zero).mp heq
    exact Prod.ext ha.symm hb.symm
  · rintro rfl
    exact ⟨1, rfl, 1, by simp⟩

/-- Larger subgroups have larger symplectic images. -/
theorem symplecticImage_mono : Monotone (symplecticImage (ι := ι)) := by
  rintro G H hle v ⟨g, hg, c, hgc⟩
  exact ⟨g, hle hg, c, hgc⟩

/-- The predicate that `V` is the **symplectic image** of `G`: every element of `G` is a scalar
multiple of `X(a) Z(b)` for some `(a, b) ∈ V`, and every `(a, b) ∈ V` arises in this way. -/
def IsSymplecticImage (G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ)
    (V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))) : Prop :=
  (∀ g ∈ G, ∃ c : ℂ, ∃ v ∈ V,
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2) ∧
    ∀ v ∈ V, ∃ g ∈ G, ∃ c : ℂ,
      (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2

/-- The defining characterization of `Subgroup.IsSymplecticImage`. -/
theorem isSymplecticImage_iff {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))} :
    G.IsSymplecticImage V ↔
      (∀ g ∈ G, ∃ c : ℂ, ∃ v ∈ V,
          (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2) ∧
        ∀ v ∈ V, ∃ g ∈ G, ∃ c : ℂ,
          (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp v.1 v.2 :=
  Iff.rfl

/-- Any subspace satisfying `G.IsSymplecticImage V` equals `G.symplecticImage`. -/
theorem IsSymplecticImage.symplecticImage_eq
    {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))} (h : G.IsSymplecticImage V) :
    G.symplecticImage = V := by
  ext v
  constructor
  · rintro ⟨g, hg, c, hgc⟩
    obtain ⟨d, w, hw, hgd⟩ := h.1 g hg
    have hc : c ≠ 0 := ne_zero_of_unit_eq_smul_pauliOp hgc
    obtain ⟨-, ha, hb⟩ :=
      (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff hc).mp (hgc.symm.trans hgd)
    have hvw : v = w := Prod.ext ha hb
    exact hvw ▸ hw
  · exact h.2 v

/-- A stabilizer group has its canonical `G.symplecticImage` as its symplectic image. -/
theorem IsStabilizerGroup.isSymplecticImage_symplecticImage (hG : G.IsStabilizerGroup) :
    G.IsSymplecticImage G.symplecticImage := by
  refine ⟨fun g hg ↦ ?_, fun _ hv ↦ hv⟩
  obtain ⟨c, -, a, b, hgc⟩ := (isStabilizerGroup_iff.mp hG).1 g hg
  exact ⟨c, (a, b), ⟨g, hg, c, hgc⟩, hgc⟩

/-- For a stabilizer group, `G.IsSymplecticImage V` is equivalent to `G.symplecticImage = V`. -/
theorem IsStabilizerGroup.isSymplecticImage_iff (hG : G.IsStabilizerGroup)
    {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))} :
    G.IsSymplecticImage V ↔ G.symplecticImage = V :=
  ⟨IsSymplecticImage.symplecticImage_eq, fun h ↦ h ▸ hG.isSymplecticImage_symplecticImage⟩

/-- A Pauli label `(a, b)` is symplectically orthogonal to `G.symplecticImage` if and only if
`X(a) Z(b)` commutes with every element of `G`. -/
theorem IsStabilizerGroup.mem_orthogonal_symplecticImage_iff (hG : G.IsStabilizerGroup)
    {a b : ι → ZMod 2} :
    (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage ↔
      ∀ g ∈ G, Commute (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (TauCeti.pauliOp a b) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h g hg
    obtain ⟨c, -, a', b', hgc⟩ := (isStabilizerGroup_iff.mp hG).1 g hg
    have hω : TauCeti.symplecticForm (a', b') (a, b) = 0 := h (a', b') ⟨g, hg, c, hgc⟩
    rw [hgc]
    exact ((TauCeti.commute_pauliOp_iff a' b' a b).mpr hω).smul_left c
  · rintro h v ⟨g, hg, c, hgc⟩
    have hc : c ≠ 0 := ne_zero_of_unit_eq_smul_pauliOp hgc
    have hcom := h g hg
    rw [hgc, Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm] at hcom
    exact (TauCeti.commute_pauliOp_iff v.1 v.2 a b).mp (smul_right_injective _ hc hcom)

/-- The symplectic image of a stabilizer group is isotropic for `TauCeti.symplecticForm`. -/
theorem IsStabilizerGroup.symplecticImage_le_orthogonal (hG : G.IsStabilizerGroup) :
    G.symplecticImage ≤ TauCeti.symplecticForm.orthogonal G.symplecticImage := by
  rintro ⟨a, b⟩ ⟨h, hh, d, hhd⟩
  refine hG.mem_orthogonal_symplecticImage_iff.mpr fun g hg ↦ ?_
  have hd : d ≠ 0 := ne_zero_of_unit_eq_smul_pauliOp hhd
  have hcom := hG.commute_coe hg hh
  rw [hhd, Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc] at hcom
  exact smul_right_injective _ hd hcom

/-- A stabilizer group and its symplectic image have the same cardinality. -/
theorem IsStabilizerGroup.natCard_eq_natCard_symplecticImage (hG : G.IsStabilizerGroup) :
    Nat.card G = Nat.card G.symplecticImage := by
  have hG1 := (isStabilizerGroup_iff.mp hG).1
  choose coeff _ lab₁ lab₂ hspec using fun g : G ↦ hG1 g.val g.property
  let f : G → G.symplecticImage := fun g ↦
    ⟨(lab₁ g, lab₂ g), g.val, g.property, coeff g, hspec g⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro g₁ g₂ heq
    have hval : (lab₁ g₁, lab₂ g₁) = (lab₁ g₂, lab₂ g₂) := congrArg Subtype.val heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hval
    exact Subtype.ext (hG.eq_of_eq_smul_pauliOp g₁.property g₂.property (hspec g₁)
      (by rw [ha, hb]; exact hspec g₂))
  · rintro ⟨v, g, hg, c, hgc⟩
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    have hc : coeff ⟨g, hg⟩ ≠ 0 := ne_zero_of_unit_eq_smul_pauliOp (hspec ⟨g, hg⟩)
    obtain ⟨-, ha, hb⟩ := (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff hc).mp
      ((hspec ⟨g, hg⟩).symm.trans hgc)
    exact Prod.ext ha hb

/-- A stabilizer group has cardinality `2 ^ dim (G.symplecticImage)`. -/
theorem IsStabilizerGroup.natCard_eq_two_pow_finrank_symplecticImage (hG : G.IsStabilizerGroup) :
    Nat.card G = 2 ^ Module.finrank (ZMod 2) G.symplecticImage := by
  let _ := Fintype.ofFinite G.symplecticImage
  rw [hG.natCard_eq_natCard_symplecticImage, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- The dimension of a stabilizer code in terms of the dimension of its symplectic image:
`dim (G.stabilizerCode) * 2 ^ dim (G.symplecticImage) = 2 ^ |ι|`. -/
theorem IsStabilizerGroup.finrank_stabilizerCode_mul_two_pow (hG : G.IsStabilizerGroup) :
    Module.finrank ℂ G.stabilizerCode * 2 ^ Module.finrank (ZMod 2) G.symplecticImage =
      2 ^ Fintype.card ι := by
  rw [← hG.natCard_eq_two_pow_finrank_symplecticImage]
  exact hG.finrank_stabilizerCode_mul_natCard

/-- The symplectic image of a stabilizer group on `|ι|` qubits has dimension at most `|ι|`. -/
theorem IsStabilizerGroup.finrank_symplecticImage_le_card (hG : G.IsStabilizerGroup) :
    Module.finrank (ZMod 2) G.symplecticImage ≤ Fintype.card ι := by
  have h := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    TauCeti.nondegenerate_symplecticForm hG.symplecticImage_le_orthogonal
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← two_mul] at h
  exact Nat.le_of_mul_le_mul_left h two_pos

/-- A stabilizer group on `|ι|` qubits has at most `2 ^ |ι|` elements. -/
theorem IsStabilizerGroup.natCard_le_two_pow (hG : G.IsStabilizerGroup) :
    Nat.card G ≤ 2 ^ Fintype.card ι := by
  rw [hG.natCard_eq_two_pow_finrank_symplecticImage]
  exact Nat.pow_le_pow_right two_pos hG.finrank_symplecticImage_le_card

private theorem IsStabilizerGroup.commute_unit_of_mem_orthogonal (hG : G.IsStabilizerGroup)
    {u : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c : ℂ} {a b : ι → ZMod 2}
    (hu : (u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b)
    (hcomm : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage) :
    ∀ g ∈ G, Commute g u := by
  intro g hg
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hu]
  exact (hG.mem_orthogonal_symplecticImage_iff.mp hcomm g hg).smul_right c

/-- Adjoining a Pauli involution `u = c • X(a) Z(b)` that commutes with `G` and whose label does
not lie in `G.symplecticImage` yields a stabilizer group. -/
theorem IsStabilizerGroup.isStabilizerGroup_sup_zpowers (hG : G.IsStabilizerGroup)
    {u : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c : ℂ} {a b : ι → ZMod 2}
    (hc : c ^ 4 = 1)
    (hu : (u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b)
    (hu2 : u * u = 1)
    (hcomm : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage)
    (hnotmem : (a, b) ∉ G.symplecticImage) :
    (G ⊔ Subgroup.zpowers u).IsStabilizerGroup := by
  have hcu := hG.commute_unit_of_mem_orthogonal hu hcomm
  obtain ⟨hG1, hG2⟩ := isStabilizerGroup_iff.mp hG
  refine isStabilizerGroup_iff.mpr ⟨fun x hx ↦ ?_, fun hneg ↦ ?_⟩
  · rcases (mem_sup_zpowers_of_commute_of_mul_self hcu hu2).mp hx with hxG | ⟨g, hg, rfl⟩
    · exact hG1 x hxG
    · obtain ⟨c₁, hc₁, a₁, b₁, hgc⟩ := hG1 g hg
      refine ⟨c₁ * c * (-1 : ℂ) ^ (b₁ ⬝ᵥ a).val, ?_, a₁ + a, b₁ + b, ?_⟩
      · have hs : ((-1 : ℂ) ^ (b₁ ⬝ᵥ a).val) ^ 4 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, mul_pow, hc₁, hc, hs, one_mul, one_mul]
      · rw [Units.val_mul, hgc, hu, smul_mul_smul_comm, TauCeti.pauliOp_mul_pauliOp, smul_smul]
  · rcases (mem_sup_zpowers_of_commute_of_mul_self hcu hu2).mp hneg with hnegG | ⟨g, hg, heq⟩
    · exact hG2 hnegG
    · have hgu : g = -u := by
        have h := congrArg (· * u) heq
        simp only [mul_assoc, hu2, mul_one, neg_mul, one_mul] at h
        exact h.symm
      exact hnotmem ⟨g, hg, -c, by rw [hgu, Units.val_neg, hu, neg_smul]⟩

/-- Adjoining a commuting `TauCeti.pauliHermUnit` whose label lies outside `G.symplecticImage`
yields a stabilizer group. -/
theorem IsStabilizerGroup.isStabilizerGroup_sup_zpowers_pauliHermUnit
    (hG : G.IsStabilizerGroup) {a b : ι → ZMod 2}
    (hcomm : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage)
    (hnotmem : (a, b) ∉ G.symplecticImage) :
    (G ⊔ Subgroup.zpowers (TauCeti.pauliHermUnit a b)).IsStabilizerGroup :=
  hG.isStabilizerGroup_sup_zpowers (I_pow_val_pow_four _) (TauCeti.coe_pauliHermUnit a b)
    (TauCeti.pauliHermUnit_mul_self a b) hcomm hnotmem

/-- Adjoining the negative of a commuting `TauCeti.pauliHermUnit` whose label lies outside
`G.symplecticImage` yields a stabilizer group. -/
theorem IsStabilizerGroup.isStabilizerGroup_sup_zpowers_neg_pauliHermUnit
    (hG : G.IsStabilizerGroup) {a b : ι → ZMod 2}
    (hcomm : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage)
    (hnotmem : (a, b) ∉ G.symplecticImage) :
    (G ⊔ Subgroup.zpowers (-TauCeti.pauliHermUnit a b)).IsStabilizerGroup :=
  hG.isStabilizerGroup_sup_zpowers
    (by
      rw [show (-Complex.I ^ (a ⬝ᵥ b).val) ^ 4 = (Complex.I ^ (a ⬝ᵥ b).val) ^ 4 by ring,
        I_pow_val_pow_four])
    (by rw [Units.val_neg, TauCeti.coe_pauliHermUnit, neg_smul])
    (by rw [neg_mul_neg]; exact TauCeti.pauliHermUnit_mul_self a b) hcomm hnotmem

/-- Adjoining a commuting Pauli involution `u = c • X(a) Z(b)` enlarges the symplectic image by
the line spanned by `(a, b)`. -/
theorem IsStabilizerGroup.symplecticImage_sup_zpowers (hG : G.IsStabilizerGroup)
    {u : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ} {c : ℂ} {a b : ι → ZMod 2}
    (hu : (u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b)
    (hu2 : u * u = 1)
    (hcomm : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage) :
    (G ⊔ Subgroup.zpowers u).symplecticImage = G.symplecticImage ⊔ (ZMod 2) ∙ (a, b) := by
  have hcu := hG.commute_unit_of_mem_orthogonal hu hcomm
  refine le_antisymm ?_ (sup_le (symplecticImage_mono le_sup_left) ?_)
  · rintro v ⟨x, hx, d, hxd⟩
    rcases (mem_sup_zpowers_of_commute_of_mul_self hcu hu2).mp hx with hxG | ⟨g, hg, rfl⟩
    · exact Submodule.mem_sup_left ⟨x, hxG, d, hxd⟩
    · obtain ⟨c₁, -, a₁, b₁, hgc⟩ := (isStabilizerGroup_iff.mp hG).1 g hg
      have hmul : ((g * u : (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ) :
          Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
          (c₁ * c * (-1 : ℂ) ^ (b₁ ⬝ᵥ a).val) • TauCeti.pauliOp (a₁ + a) (b₁ + b) := by
        rw [Units.val_mul, hgc, hu, smul_mul_smul_comm, TauCeti.pauliOp_mul_pauliOp, smul_smul]
      have hd : d ≠ 0 := ne_zero_of_unit_eq_smul_pauliOp hxd
      obtain ⟨-, ha, hb⟩ :=
        (TauCeti.smul_pauliOp_eq_smul_pauliOp_iff hd).mp (hxd.symm.trans hmul)
      have hv : v = (a₁, b₁) + (a, b) := Prod.ext ha hb
      rw [hv]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨g, hg, c₁, hgc⟩)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (a, b)))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨u, Subgroup.mem_sup_right (Subgroup.mem_zpowers u), c, hu⟩

end Subgroup

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_codim_one_of_finrank_succ {k : ℕ}
    {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))} [Module.Finite (ZMod 2) V]
    (hk : Module.finrank (ZMod 2) V = k + 1) :
    ∃ (V' : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)))
      (w : (ι → ZMod 2) × (ι → ZMod 2)),
      V' ≤ V ∧ w ∈ V ∧ Module.finrank (ZMod 2) V' = k ∧ w ∉ V' ∧ V' ⊔ (ZMod 2) ∙ w = V := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hk
  let f : Fin k → (ι → ZMod 2) × (ι → ZMod 2) := fun i ↦ (b i.castSucc).val
  let w : (ι → ZMod 2) × (ι → ZMod 2) := (b (Fin.last k)).val
  let V' : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range f)
  have hV'le : V' ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (b _).property)
  have hf_li : LinearIndependent (ZMod 2) f :=
    (b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective k)).map' V.subtype
      V.ker_subtype
  refine ⟨V', w, hV'le, (b (Fin.last k)).property,
    by rw [finrank_span_eq_card hf_li, Fintype.card_fin], ?_, ?_⟩
  · intro hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
    have hsum : ∑ i : Fin k, c i • b i.castSucc = b (Fin.last k) := Subtype.ext (by
      simpa [f, w] using hc)
    have hcoeff := congrArg (fun x : V ↦ b.repr x (Fin.last k)) hsum
    simp [map_sum, Fin.castSucc_ne_last] at hcoeff
  · refine le_antisymm
      (sup_le hV'le ((Submodule.span_singleton_le_iff_mem _ _).mpr (b _).property)) ?_
    intro x hx
    have hrepr : ∑ i : Fin (k + 1), b.repr ⟨x, hx⟩ i • (b i).val = x := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [← hrepr, Fin.sum_univ_castSucc]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))

private theorem exists_isStabilizerGroup_of_le_orthogonal_aux (k : ℕ)
    {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    (hV : V ≤ symplecticForm.orthogonal V)
    (hk : Module.finrank (ZMod 2) V = k) :
    ∃ G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ,
      G.IsStabilizerGroup ∧ G.IsSymplecticImage V := by
  induction k generalizing V with
  | zero =>
    have hbot : V = ⊥ := (Submodule.finrank_eq_zero).mp hk
    refine ⟨⊥, Subgroup.isStabilizerGroup_bot, ?_⟩
    rw [Subgroup.isStabilizerGroup_bot.isSymplecticImage_iff, Subgroup.symplecticImage_bot, hbot]
  | succ k ih =>
    obtain ⟨V', w, hV'le, hwV, hV'dim, hw_not_mem, hsup⟩ := exists_codim_one_of_finrank_succ hk
    have hV'iso : V' ≤ symplecticForm.orthogonal V' :=
      hV'le.trans (hV.trans (LinearMap.BilinForm.orthogonal_le hV'le))
    obtain ⟨G', hG', himg'⟩ := ih hV'iso hV'dim
    have heq' : G'.symplecticImage = V' := himg'.symplecticImage_eq
    have hw_comm : w ∈ symplecticForm.orthogonal G'.symplecticImage := by
      rw [heq']
      exact (LinearMap.BilinForm.orthogonal_le hV'le) (hV hwV)
    have hw_not : w ∉ G'.symplecticImage := heq'.symm ▸ hw_not_mem
    have hG := hG'.isStabilizerGroup_sup_zpowers_pauliHermUnit hw_comm hw_not
    refine ⟨G' ⊔ Subgroup.zpowers (pauliHermUnit w.1 w.2), hG, ?_⟩
    rw [hG.isSymplecticImage_iff,
      hG'.symplecticImage_sup_zpowers (coe_pauliHermUnit w.1 w.2)
        (pauliHermUnit_mul_self w.1 w.2) hw_comm, heq', hsup]

/-- **Every isotropic subspace arises from a stabilizer group**: if
`V ≤ TauCeti.symplecticForm.orthogonal V`, then there is a stabilizer group `G` with symplectic
image `V` (whose code therefore satisfies `dim (G.stabilizerCode) * 2 ^ dim V = 2 ^ |ι|`). -/
theorem exists_isStabilizerGroup_of_le_orthogonal
    {V : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    (hV : V ≤ symplecticForm.orthogonal V) :
    ∃ G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ,
      G.IsStabilizerGroup ∧ G.IsSymplecticImage V :=
  exists_isStabilizerGroup_of_le_orthogonal_aux (Module.finrank (ZMod 2) V) hV rfl

end TauCeti
