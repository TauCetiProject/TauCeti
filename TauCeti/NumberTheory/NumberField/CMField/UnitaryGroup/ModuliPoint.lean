/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Reflection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMType.SolutionLattice

/-!
# Signed frames, moduli points and their isomorphisms at a level

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones, `Φ` a CM type of `E`
with a base embedding `φ₀ ∈ Φ`, and `n` a finite index set. The space `(E ⊗ ℝ)ⁿ` is written in
the coordinates `Φ → n → ℂ` given by `Φ`, where `Eⁿ` sits diagonally
(`TauCeti.CMType.vecEmbedding`) and `z ∈ Mₙ(E)` acts by `φ(z)` in the coordinate `φ`
(`TauCeti.CMType.matrixAction`).

* `(x, J)`, with `x ∈ GL_n(𝔸_f)` and `J ∈ Mₙ(ℂ)`, is a *signed frame* if `x` is a frame for some
  `β ∈ Mₙ(E)` (`TauCeti.IsFrameFor`: `x* β x = ε·1` with `ε ∈ Ô_ℚ^×`) such that `φ₀(β) J` is
  positive definite and `φ(β)` is positive definite for every `φ ∈ Φ` other than `φ₀`. When `J`
  is a negative reflection `u wᵀ - 1` (`Matrix.IsNegReflection`, `1` on a line and `-1` on a
  complement), the hermitian matrix `φ₀(β) = (φ₀(β) J) J` is congruent to a conjugate of `J`, so
  the form of `β` has signature `(1, n - 1)` at `φ₀` and is definite at the other embeddings.
* A *moduli point* with marked vectors indexed by `ι` is `a = (x, J, P)` with `(x, J)` a signed
  frame, `J` a negative reflection and `P : ι → (E ⊗ ℝ)ⁿ`. It is a datum of linear algebra, not a
  point of a moduli space: the complex torus `(E ⊗ ℝ)ⁿ / (Eⁿ ∩ x Ôⁿ)` with the complex structure of
  a period map for `J` (`TauCeti.CMType.IsPeriodMap`), the points `P` marked on it.
* The monoid `GU⁺` of unitary similitudes with integral inverse (`TauCeti.unitarySimilitudesPlus`)
  and the integers `α ∈ 𝓞_Eᶥ` act on the right: `a·(g, α) = (x g, J, (α_i P_i)_i)`.
* For a subgroup `K ⊆ GL_n(𝔸_f)`, `z ∈ GL_n(E)` is an *isomorphism `a ≅_K b` at level `K`* if
  `x_b⁻¹ z x_a ∈ K`, `φ₀(z) J_a φ₀(z)⁻¹ = J_b` and `z P_{a,i} - P_{b,i}` lies in the image of
  `Eⁿ ∩ x_b Ôⁿ` for every `i`. When `K ⊆ GL_n(Ô)`, so that `K` preserves `Ôⁿ`, being isomorphic
  at level `K` is an equivalence relation, and the action of `(g, α)` turns an isomorphism at
  level `K` into one at level `g⁻¹ K g`.

## Main definitions

* `TauCeti.IsSignedFrame Φ φ₀ x J`: `(x, J)` is a signed frame.
* `TauCeti.ModuliPoint Φ φ₀ n ι`: moduli points with marked vectors indexed by `ι`.
* `TauCeti.ModuliPoint.act`: the right action `a·(g, α)`.
* `TauCeti.ModuliPoint.IsLevelIso K z a b`: `z` is an isomorphism `a ≅_K b` at level `K`.

## Main results

* `TauCeti.IsSignedFrame.mul`, `TauCeti.IsSignedFrame.map_mul`: signed frames are preserved by
  unitary similitudes on the right and, conjugating `J` by `φ₀(z)`, by `z ∈ GL_n(E)` on the left.
* `TauCeti.isSignedFrame_mul_iff`: for `g ∈ GU` and `z ∈ GL_n(E)`, `(x g, J)` is a signed frame
  if and only if `(z x, φ₀(z) J φ₀(z)⁻¹)` is.
* `TauCeti.isSignedFrame_one_map_mul_mul_iff`: definite frames, those `x` with `(x, 1)` a signed
  frame, are stable under `GL_n(E)` on the left and `GU` on the right.
* `TauCeti.ModuliPoint.exists_isPeriodMap`: the reflection of a moduli point has a period map.
* `TauCeti.ModuliPoint.act_one`, `TauCeti.ModuliPoint.act_act`: the action is a right action.
* `TauCeti.ModuliPoint.isLevelIso_equivalence`: for integral levels or no marks, level isomorphism
  is an equivalence relation.
* `TauCeti.ModuliPoint.unmarkedLevelIsoSetoid`: level isomorphism without marked vectors.
* `TauCeti.ModuliPoint.IsLevelIso.act`: an isomorphism at level `K` is one between the moved
  points at level `g⁻¹ K g`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/Uniformisation/AdelicFrames`
  (`New.Variety.IsSignedFrame`, `New.Variety.IsSignedFrame.mul`, `New.Variety.ModuliPoint`,
  `New.Variety.ModuliPoint.act`, `New.Variety.ModuliPoint.IsLevelIso`); Apache 2.0, Copyright
  2026 Anthropic, PBC. The definitions follow those declarations, with the marked vectors indexed
  by any type, the coordinates `Φ → n → ℂ` in place of the infinite places, and the signed-frame
  lemma split into its left and right halves. The same commit, file
  `Lib/Shimura/Transfer/MarkedPairs` (`New.Variety.isSignedFrame_mul_iff`), is the source of
  `TauCeti.isSignedFrame_mul_iff`.
* M. Rapoport, B. Smithling, W. Zhang, *Arithmetic diagonal cycles on unitary Shimura varieties*,
  arXiv:1710.06962, (1.4)–(1.5) and Remark 5.3 (the remark on the parity of `|n|`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

universe u v

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) (φ₀ : Φ)
  {n : Type v} [Fintype n] [DecidableEq n]

/-- `(x, J)` is a **signed frame** if `x ∈ GL_n(𝔸_f)` is a frame for some `β ∈ Mₙ(E)` such that
`φ₀(β) J` is positive definite and `φ(β)` is positive definite for every `φ ∈ Φ` other than the
base embedding `φ₀`. -/
def IsSignedFrame (x : GL n 𝔸ᶠ[E]) (J : Matrix n n ℂ) : Prop :=
  ∃ β : Matrix n n E, IsFrameFor E β x ∧ (β.map (φ₀ : E →+* ℂ) * J).PosDef ∧
    ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef

variable {Φ φ₀}

theorem isSignedFrame_iff {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} :
    IsSignedFrame Φ φ₀ x J ↔ ∃ β : Matrix n n E, IsFrameFor E β x ∧
      (β.map (φ₀ : E →+* ℂ) * J).PosDef ∧ ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef :=
  Iff.rfl

/-- `(1, 1)` is a signed frame, for the matrix `β = 1`. -/
theorem isSignedFrame_one : IsSignedFrame Φ φ₀ (1 : GL n 𝔸ᶠ[E]) 1 :=
  ⟨1, isFrameFor_one, by simpa using PosDef.one, fun _ _ ↦ by simpa using PosDef.one⟩

/-- **Signed frames under unitary similitudes**: if `(x, J)` is a signed frame and `g ∈ GU`, then
`(x g, J)` is a signed frame, for a positive rational multiple of the matrix of `x`. -/
theorem IsSignedFrame.mul {x g : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (h : IsSignedFrame Φ φ₀ x J)
    (hg : g ∈ unitarySimilitudes E n) : IsSignedFrame Φ φ₀ (x * g) J := by
  obtain ⟨β, hβ, h₀, hφ⟩ := h
  obtain ⟨c, hc, hβc⟩ := hβ.exists_pos_isFrameFor_mul hg
  have hc' : (0 : ℂ) < c := by
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  have hmap (φ : E →+* ℂ) : ((c : E) • β).map φ = (c : ℂ) • β.map φ := by
    ext i j
    simp
  refine ⟨(c : E) • β, hβc, ?_, fun φ hne ↦ ?_⟩
  · rw [hmap, Matrix.smul_mul]
    exact h₀.smul hc'
  · rw [hmap]
    exact (hφ φ hne).smul hc'

/-- **Signed frames under a rational change of basis**: if `(x, J)` is a signed frame and
`z ∈ GL_n(E)`, then `(z x, φ₀(z) J φ₀(z)⁻¹)` is a signed frame, for the matrix
`(z⁻¹)* β z⁻¹`. -/
theorem IsSignedFrame.map_mul {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (h : IsSignedFrame Φ φ₀ x J)
    (z : GL n E) :
    IsSignedFrame Φ φ₀ (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x)
      (ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J) := by
  obtain ⟨β, hβ, h₀, hφ⟩ := h
  -- every complex embedding of the CM field `E` commutes with conjugation
  have hmap (φ : E →+* ℂ) : (star ((z⁻¹ : GL n E) : Matrix n n E) * β * (z⁻¹ : GL n E)).map φ =
      star (((GeneralLinearGroup.map φ z)⁻¹ : GL n ℂ) : Matrix n n ℂ) * β.map φ *
        (((GeneralLinearGroup.map φ z)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp only [Matrix.map_mul, ← map_inv, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose,
      conjTranspose_map φ fun e ↦ by simp [complexEmbedding_complexConj]]
  refine ⟨star ((z⁻¹ : GL n E) : Matrix n n E) * β * (z⁻¹ : GL n E), ?_, ?_, fun φ hne ↦ ?_⟩
  · have hx : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z⁻¹ *
        (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) = x := by
      rw [map_inv, inv_mul_cancel_left]
    rw [← isFrameFor_map_mul_iff, hx]
    exact hβ
  · -- the factor `φ₀(z)⁻¹` of the new matrix cancels the conjugation of `J` by `φ₀(z)`
    rw [hmap, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (β.map _) J, ← Matrix.mul_assoc]
    exact (GeneralLinearGroup.map _ z)⁻¹.isUnit.posDef_star_left_conjugate_iff.2 h₀
  · rw [hmap]
    exact (GeneralLinearGroup.map _ z)⁻¹.isUnit.posDef_star_left_conjugate_iff.2 (hφ φ hne)

/-- **Signed frames under similitudes and rational changes of basis**: for `g ∈ GU` and
`z ∈ GL_n(E)`, `(x g, J)` is a signed frame if and only if `(z x, φ₀(z) J φ₀(z)⁻¹)` is. -/
theorem isSignedFrame_mul_iff {x g : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (z : GL n E)
    (hg : g ∈ unitarySimilitudes E n) :
    IsSignedFrame Φ φ₀ (x * g) J ↔
      IsSignedFrame Φ φ₀ (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x)
        (ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- undo `g`, then move by `z`
    simpa [mul_assoc] using (h.mul (inv_mem hg)).map_mul z
  · -- move back by `z⁻¹`, then apply `g`
    simpa [mul_assoc, map_inv, smul_smul] using (h.map_mul z⁻¹).mul hg

/-- Being a definite frame is unchanged by `GL_n(E)` on the left and `GU` on the right. -/
theorem isSignedFrame_one_map_mul_mul_iff (z : GL n E) {x g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E n) :
    IsSignedFrame Φ φ₀ (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x * g) 1 ↔
      IsSignedFrame Φ φ₀ x 1 := by
  rw [mul_assoc]
  have h₁ := isSignedFrame_mul_iff (Φ := Φ) (φ₀ := φ₀) (x := x * g) (J := 1) z (one_mem _)
  have h₂ := isSignedFrame_mul_iff (Φ := Φ) (φ₀ := φ₀) (x := x) (J := 1) 1 hg
  simp only [mul_one, map_one, one_mul, smul_one] at h₁ h₂
  rw [← h₁, h₂]

variable (Φ φ₀ n) in
/-- A **moduli point** with marked vectors indexed by `ι`: a signed frame `(x, J)` whose matrix
`J` is a negative reflection, together with vectors `P_i` of `(E ⊗ ℝ)ⁿ`, written in the
coordinates `Φ → n → ℂ`.

*Remark*, not formalised here: there are no moduli points when `|n|` is even, and there are some
when `|n|` is odd. Let `|n|` be even and nonzero, and let `β` be the matrix of the signed frame.
Then `x* β x = ε·1` makes `det β` a norm from `E` at every finite place of the totally real
subfield of `E`, as `ε ^ |n|` is a square. But `det β` is negative at `φ₀` and positive at the
other embeddings in `Φ`, which contradicts the product formula for the norm residue symbol of `E`
over its totally real subfield. See Rapoport–Smithling–Zhang, (1.4)–(1.5), for the product formula
and the existence of hermitian spaces with given completions, and Remark 5.3 there for a parity
condition of the same kind. -/
@[ext]
structure ModuliPoint (ι : Type*) where
  /-- The finite adelic frame `x`, which gives the lattice `Eⁿ ∩ x Ôⁿ`. -/
  frame : GL n 𝔸ᶠ[E]
  /-- The matrix `J`, which gives the complex structure at the base embedding `φ₀`. -/
  reflection : Matrix n n ℂ
  /-- The marked vectors `P_i`. -/
  markedPoint : ι → Φ → n → ℂ
  /-- `(x, J)` is a signed frame. -/
  isSignedFrame : IsSignedFrame Φ φ₀ frame reflection
  /-- `J` is a negative reflection, `1` on a line and `-1` on a complement. -/
  isNegReflection : reflection.IsNegReflection

namespace ModuliPoint

variable {ι : Type*} (a b c : ModuliPoint Φ φ₀ n ι)

/-- The reflection of a moduli point is an involution. -/
theorem reflection_mul_self : a.reflection * a.reflection = 1 :=
  a.isNegReflection.mul_self

/-- The reflection of a moduli point has a period map: a complex structure on `(E ⊗ ℝ)ⁿ` that is
`i J` at `φ₀` and `i` at the other embeddings of `Φ`. -/
theorem exists_isPeriodMap :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : Module ℂ W)
      (_ : IsScalarTower ℝ ℂ W) (Q : (Φ → n → ℂ) ≃ₗ[ℝ] W), CMType.IsPeriodMap Φ φ₀ a.reflection Q :=
  CMType.exists_isPeriodMap (Φ := Φ) (φ₀ := φ₀) a.reflection_mul_self

/-- The **right action** `a·(g, α) = (x g, J, (α_i P_i)_i)` of `g ∈ GU⁺` and of integers
`α ∈ 𝓞_Eᶥ`, where `α_i` acts on `(E ⊗ ℝ)ⁿ` as the scalar matrix `α_i`. -/
def act (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) : ModuliPoint Φ φ₀ n ι where
  frame := a.frame * g
  reflection := a.reflection
  markedPoint i := Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (a.markedPoint i)
  isSignedFrame := a.isSignedFrame.mul (unitarySimilitudesPlus_le g.property)
  isNegReflection := a.isNegReflection

@[simp]
theorem act_frame (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) :
    (a.act g α).frame = a.frame * g :=
  (rfl)

@[simp]
theorem act_reflection (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) :
    (a.act g α).reflection = a.reflection :=
  (rfl)

@[simp]
theorem act_markedPoint (g : unitarySimilitudesPlus E n) (α : ι → 𝓞 E) (i : ι) :
    (a.act g α).markedPoint i =
      Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (a.markedPoint i) :=
  (rfl)

@[simp]
theorem act_one : a.act 1 1 = a := by
  ext : 1
  · simp
  · simp
  · funext i
    simp

/-- The action is a right action: `(a·(g, α))·(g', α') = a·(g g', α' α)`. -/
theorem act_act (g g' : unitarySimilitudesPlus E n) (α α' : ι → 𝓞 E) :
    (a.act g α).act g' α' = a.act (g * g') (α' * α) := by
  ext : 1
  · simp [mul_assoc]
  · simp
  · funext i
    simp only [act_markedPoint, Pi.mul_apply, map_mul, CMType.matrixAction_mul_apply]

variable (K : Subgroup (GL n 𝔸ᶠ[E]))

/-- `z ∈ GL_n(E)` is an **isomorphism `a ≅_K b` at level `K`** between moduli points
`a = (x, J, P)` and `b = (x', J', P')`: `x'⁻¹ z x ∈ K`, `φ₀(z) J φ₀(z)⁻¹ = J'`, and every
`z P_i - P'_i` lies in the image of `Eⁿ ∩ x' Ôⁿ` in `(E ⊗ ℝ)ⁿ`. -/
@[mk_iff]
structure IsLevelIso (z : GL n E) (a b : ModuliPoint Φ φ₀ n ι) : Prop where
  /-- `x'⁻¹ z x` lies in the level `K`. -/
  mem_level : b.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame ∈ K
  /-- `z` conjugates `J` to `J'` at `φ₀`. -/
  reflection_eq :
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection = b.reflection
  /-- `z` carries each marked vector of `a` to that of `b`, modulo the lattice of `x'`. -/
  sub_mem (i : ι) : Φ.matrixAction z (a.markedPoint i) - b.markedPoint i ∈
    b.frame.frameLattice.toAddSubgroup.map Φ.vecEmbedding

variable {K a b c}

omit [IsCMField E] in
/-- If `x'⁻¹ z x ∈ GL_n(Ô)`, then `z` carries the image of `Eⁿ ∩ x Ôⁿ` into that of
`Eⁿ ∩ x' Ôⁿ`. -/
private theorem matrixAction_mem_map_frameLattice {x x' : GL n 𝔸ᶠ[E]} {z : GL n E}
    (hz : x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x ∈
      (integralGL E n).range)
    {P : Φ → n → ℂ} (hP : P ∈ x.frameLattice.toAddSubgroup.map Φ.vecEmbedding) :
    Φ.matrixAction z P ∈ x'.frameLattice.toAddSubgroup.map Φ.vecEmbedding := by
  refine CMType.matrixAction_mem_map_frameLattice (fun i j ↦ ?_) hP
  simpa using (mem_range_integralGL_iff.1 hz).1 i j

/-- Every moduli point is isomorphic to itself at every level, through `z = 1`. -/
theorem IsLevelIso.refl (K : Subgroup (GL n 𝔸ᶠ[E])) (a : ModuliPoint Φ φ₀ n ι) :
    IsLevelIso K 1 a a where
  mem_level := by simp
  reflection_eq := by simp
  sub_mem i := by simp

/-- The inverse of an isomorphism `a ≅_K b` is an isomorphism `b ≅_K a`, provided
`K ⊆ GL_n(Ô)` when there are marked vectors. -/
theorem IsLevelIso.symm (hK : Nonempty ι → K ≤ (integralGL E n).range)
    {z : GL n E} (h : IsLevelIso K z a b) :
    IsLevelIso K z⁻¹ b a := by
  have hk : a.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z⁻¹ * b.frame ∈ K := by
    simpa [mul_assoc] using inv_mem h.mem_level
  refine ⟨hk, ?_, fun i ↦ ?_⟩
  · rw [← h.reflection_eq, map_inv, map_inv, inv_smul_smul]
  · -- `z⁻¹ P'_i - P_i = -z⁻¹ (z P_i - P'_i)`
    have e : Φ.matrixAction ↑z⁻¹ (b.markedPoint i) - a.markedPoint i =
        -Φ.matrixAction ↑z⁻¹ (Φ.matrixAction z (a.markedPoint i) - b.markedPoint i) := by
      rw [map_sub, Matrix.coe_units_inv, CMType.matrixAction_inv_matrixAction, neg_sub]
    rw [e]
    exact neg_mem (matrixAction_mem_map_frameLattice (hK ⟨i⟩ hk) (h.sub_mem i))

/-- Isomorphisms `a ≅_K b` and `b ≅_K c` compose to an isomorphism `a ≅_K c`, provided
`K ⊆ GL_n(Ô)` when there are marked vectors. -/
theorem IsLevelIso.trans (hK : Nonempty ι → K ≤ (integralGL E n).range) {z z' : GL n E}
    (h : IsLevelIso K z a b) (h' : IsLevelIso K z' b c) : IsLevelIso K (z' * z) a c := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa [mul_assoc] using mul_mem h'.mem_level h.mem_level
  · rw [map_mul, map_mul, mul_smul, h.reflection_eq, h'.reflection_eq]
  · -- `z' z P_i - P''_i = z' (z P_i - P'_i) + (z' P'_i - P''_i)`
    have e : Φ.matrixAction ↑(z' * z) (a.markedPoint i) - c.markedPoint i =
        Φ.matrixAction z' (Φ.matrixAction z (a.markedPoint i) - b.markedPoint i) +
          (Φ.matrixAction z' (b.markedPoint i) - c.markedPoint i) := by
      rw [Units.val_mul, CMType.matrixAction_mul_apply, map_sub, sub_add_sub_cancel]
    rw [e]
    exact add_mem (matrixAction_mem_map_frameLattice (hK ⟨i⟩ h'.mem_level) (h.sub_mem i))
      (h'.sub_mem i)

/-- **Isomorphism at a level is an equivalence relation** on moduli points, provided
`K ⊆ GL_n(Ô)` when there are marked vectors. -/
theorem isLevelIso_equivalence (hK : Nonempty ι → K ≤ (integralGL E n).range) :
    Equivalence fun a b : ModuliPoint Φ φ₀ n ι ↦ ∃ z, IsLevelIso K z a b :=
  ⟨fun a ↦ ⟨1, .refl K a⟩, fun ⟨z, h⟩ ↦ ⟨z⁻¹, h.symm hK⟩,
    fun ⟨z, h⟩ ⟨z', h'⟩ ↦ ⟨z' * z, h.trans hK h'⟩⟩

/-- The setoid of isomorphism at level `K` for moduli points with no marked vectors. -/
abbrev unmarkedLevelIsoSetoid [IsEmpty ι] (K : Subgroup (GL n 𝔸ᶠ[E])) :
    Setoid (ModuliPoint Φ φ₀ n ι) where
  r a b := ∃ z, IsLevelIso K z a b
  iseqv := isLevelIso_equivalence fun ⟨i⟩ ↦ isEmptyElim i

/-- The isomorphism classes at level `K` of moduli points without marked vectors. -/
abbrev UnmarkedLevelIsoQuotient [IsEmpty ι] (K : Subgroup (GL n 𝔸ᶠ[E])) :=
  Quotient (unmarkedLevelIsoSetoid (Φ := Φ) (φ₀ := φ₀) (ι := ι) K)

/-- **Isomorphisms under the action**: an isomorphism `a ≅_K b` at level `K` is an isomorphism
`a·(g, α) ≅ b·(g, α)` at level `g⁻¹ K g`, the subgroup of the `k` with `g k g⁻¹ ∈ K`. -/
theorem IsLevelIso.act {z : GL n E} (h : IsLevelIso K z a b) (g : unitarySimilitudesPlus E n)
    (α : ι → 𝓞 E) :
    IsLevelIso (K.comap (MulAut.conj (g : GL n 𝔸ᶠ[E])).toMonoidHom) z (a.act g α) (b.act g α) := by
  refine ⟨?_, h.reflection_eq, fun i ↦ ?_⟩
  · simpa [mul_assoc] using h.mem_level
  · -- `α_i` commutes with `z`, and `α_i (Eⁿ ∩ x' Ôⁿ) ⊆ Eⁿ ∩ x' g Ôⁿ` as `g⁻¹` is integral
    obtain ⟨y, hy, hyP⟩ := h.sub_mem i
    refine ⟨algebraMap (𝓞 E) E (α i) • y, GeneralLinearGroup.frameLattice_le_frameLattice_mul
      (mem_unitarySimilitudesPlus_iff.1 g.property).2 ?_, ?_⟩
    · simpa only [algebraMap_smul] using Submodule.smul_mem _ (α i) hy
    · have hcomm : (z : Matrix n n E) * scalar n (algebraMap (𝓞 E) E (α i)) =
          scalar n (algebraMap (𝓞 E) E (α i)) * (z : Matrix n n E) :=
        (scalar_commute _ (fun _ ↦ Commute.all _ _) _).symm
      calc Φ.vecEmbedding (algebraMap (𝓞 E) E (α i) • y)
          = Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (Φ.vecEmbedding y) := by
            rw [CMType.matrixAction_vecEmbedding]
            congr 1
            ext j
            simp [Matrix.scalar_apply, mulVec_diagonal]
        _ = Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i)) * (z : Matrix n n E))
                (a.markedPoint i) -
              Φ.matrixAction (scalar n (algebraMap (𝓞 E) E (α i))) (b.markedPoint i) := by
            rw [hyP, map_sub, CMType.matrixAction_mul_apply]
        _ = _ := by rw [← hcomm, CMType.matrixAction_mul_apply, act_markedPoint, act_markedPoint]

end ModuliPoint

end TauCeti
