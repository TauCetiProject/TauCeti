/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Analysis.Matrix.HermitianCongruence
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Finiteness of the classes of definite frames

Let `E` be a CM field. A frame for a matrix `β` over `E` is an element `x` of `GL_n(𝔸_f)` with
`x* β x` a scalar in `Ô_ℚ^×`. This file proves that the frames for matrices that are positive
definite at some complex embedding lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for
every open subgroup `V` of `GL_n(𝔸_f)`.

The proof is reduction theory. Choose `a` over `E_∞` with `a* β a` unitary, and a Minkowski basis
`Y ∈ GL_n(E)` at `(a, x)`. Definiteness makes the diagonal entries of the Gram matrix `G = Y* β Y`
nonzero, and this bounds the profile of `Y` from below. So `G⁻¹` lies in a finite set, and
`Y* β x`, which is a frame for `G⁻¹`, lies in a compact set.

## Main results

* `TauCeti.exists_finite_isCompact_forall_exists_isFrameFor`: definite frames are `z y` with `z`
  rational, `y` in a fixed compact set and a frame for one of finitely many matrices.
* `TauCeti.finite_doubleCosetMk_image_setOf_isFrameFor_posDef`: definite frames have finitely many
  classes.
* `TauCeti.finite_doubleCosetMk_image_setOf_isSignedFrame`: signed frames have finitely many
  classes, if the CM type has at least two embeddings.
* `TauCeti.finite_doubleCosetMk_image_setOf_isSignedFrame_one`: the points `x` with `(x, 1)` a
  signed frame have finitely many classes, for every CM type.

## Provenance

The results correspond to `New.Variety.finite_isSignedFrame_classes` and the finiteness of the
definite classes in `Lib/Shimura/TraceFormula/DefiniteTrace.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The
statements for all matrices positive definite at one embedding, and the proof from a Minkowski
basis, are new here.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The base change of `GL_n` along `E → R` commutes with the conjugate transpose. -/
private theorem star_map_algebraMap {R : Type*} [CommRing R] [StarRing R] [Algebra E R]
    [StarModule E R] (Y : GL n E) :
    star (GeneralLinearGroup.map (algebraMap E R) Y) =
      GeneralLinearGroup.map (algebraMap E R) (star Y) :=
  Units.ext (conjTranspose_map _ fun _ ↦ algebraMap_star_comm _).symm

/-- An invertible hermitian matrix over `E` is congruent over `E_∞` to a unitary matrix. -/
private theorem exists_star_mul_map_mul_mem_unitarySubgroup {β : GL n E}
    (hβ : (β : Matrix n n E).IsHermitian) :
    ∃ a : GL n (InfiniteAdeleRing E),
      star a * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) β * a ∈
        unitarySubgroup (GL n (InfiniteAdeleRing E)) := by
  have hw (w : InfinitePlace E) : ∃ a : GL n ℂ,
      ((star a * GeneralLinearGroup.map w.embedding β * a : GL n ℂ) : Matrix n n ℂ) ∈
        unitaryGroup n ℂ :=
    IsHermitian.exists_star_mul_mul_mem_unitaryGroup (hβ.map _ fun x ↦ by
      simp [complexEmbedding_complexConj])
  choose a ha using hw
  -- the matrix over `E_∞` with component `a w` at `w`, and its inverse
  let A (a : InfinitePlace E → Matrix n n ℂ) : Matrix n n (InfiniteAdeleRing E) :=
    of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦ a w i j
  have hA (a : InfinitePlace E → Matrix n n ℂ) (w : InfinitePlace E) :
      (A a).map (infiniteAdeleToComplex E w) = a w :=
    Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm a w
  have hinv (a b : InfinitePlace E → Matrix n n ℂ) (h : ∀ w, a w * b w = 1) : A a * A b = 1 :=
    Matrix.ext_map_infiniteAdeleToComplex fun w ↦ by
      rw [Matrix.map_mul, hA, hA, h, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨A fun w ↦ a w, A fun w ↦ ((a w)⁻¹ : GL n ℂ), hinv _ _ fun w ↦ (a w).mul_inv,
    hinv _ _ fun w ↦ (a w).inv_mul⟩, ?_⟩
  rw [mem_unitarySubgroup_iff, mem_unitary_units_iff]
  refine Matrix.mem_unitaryGroup_iff'.2
    ((conjTranspose_mul_self_eq_one_iff_forall_infinitePlace _).2 fun w ↦ ?_)
  have key : (((star (⟨A fun w ↦ a w, A fun w ↦ ((a w)⁻¹ : GL n ℂ),
      hinv _ _ fun w ↦ (a w).mul_inv, hinv _ _ fun w ↦ (a w).inv_mul⟩ :
        GL n (InfiniteAdeleRing E)) * GeneralLinearGroup.map (algebraMap E _) β *
        ⟨A fun w ↦ a w, A fun w ↦ ((a w)⁻¹ : GL n ℂ), hinv _ _ fun w ↦ (a w).mul_inv,
          hinv _ _ fun w ↦ (a w).inv_mul⟩ : GL n (InfiniteAdeleRing E)) :
        Matrix n n (InfiniteAdeleRing E)).map (infiniteAdeleToComplex E w)) =
      ((star (a w) * GeneralLinearGroup.map w.embedding β * a w : GL n ℂ) : Matrix n n ℂ) := by
    simp only [Units.val_mul, Units.coe_star, Matrix.map_mul, map_star_infiniteAdeleToComplex, hA,
      GeneralLinearGroup.val_map_apply, Matrix.map_map, ← RingHom.coe_comp,
      infiniteAdeleToComplex_comp_algebraMap]
  have := Matrix.mem_unitaryGroup_iff'.1 (ha w)
  rw [← key] at this
  dsimp only
  rw [show (fun a : InfiniteAdeleRing E ↦ InfinitePlace.Completion.extensionEmbedding w (a w)) =
    infiniteAdeleToComplex E w from funext fun a ↦ (infiniteAdeleToComplex_apply w a).symm]
  exact this

variable (E n) in
omit [IsCMField E] in
/-- There is a compact subset of `GL_n(𝔸_f)` containing the scalar matrices of `Ô_ℚ^×`. -/
private theorem exists_isCompact_forall_scalar_zhatUnitsMap_mem :
    ∃ T : Set (GL n 𝔸ᶠ[E]), IsCompact T ∧
      ∀ ε, GeneralLinearGroup.scalar n (zhatUnitsMap E ε) ∈ T := by
  refine ⟨((integralGL E n (R := 𝓞 E)).range : Set (GL n 𝔸ᶠ[E])), by
    simpa using isCompact_principalLevel E n (⊤ : Ideal (𝓞 E)),
    fun ε ↦ mem_range_integralGL_iff.2 ⟨fun i j ↦ ?_,
    fun i j ↦ ?_⟩⟩
  · rcases eq_or_ne i j with rfl | h
    · simpa [-coe_zhatUnitsMap, -mem_integralAdeles] using zhatUnitsMap_mem_integralAdeles ε
    · simp [h, zero_mem, -mem_integralAdeles]
  · rw [← map_inv, ← map_inv]
    rcases eq_or_ne i j with rfl | h
    · simpa [-coe_zhatUnitsMap, -map_inv, -mem_integralAdeles] using
        zhatUnitsMap_mem_integralAdeles (E := E) ε⁻¹
    · simp [h, zero_mem, -map_inv, -mem_integralAdeles]

/-- The archimedean component of a dyadic diagonal is hermitian. -/
private theorem star_dyadicDiagonal_fst (e : n → ℤ) :
    star (dyadicDiagonal E e).1 = (dyadicDiagonal E e).1 := by
  refine Units.ext ?_
  simp only [Units.coe_star, star_eq_conjTranspose, coe_dyadicDiagonal_fst,
    diagonal_conjTranspose]
  refine congrArg _ (funext fun i ↦ ?_)
  simp only [Pi.star_apply, ← algebraMap_star_comm, star_zpow₀, star_ofNat]

/-- The Gram matrix `Y* β Y` over `R`, for a basis `Y = a A δ` over `R` with `δ` hermitian. -/
private theorem map_star_mul_mul_eq {R : Type*} [CommRing R] [StarRing R] [Algebra E R]
    [StarModule E R] {β Y : GL n E} {a A δ : GL n R} (hδ : star δ = δ)
    (hY : GeneralLinearGroup.map (algebraMap E R) Y = a * A * δ) :
    GeneralLinearGroup.map (algebraMap E R) (star Y * β * Y) =
      δ * (star A * (star a * GeneralLinearGroup.map (algebraMap E R) β * a) * A) * δ := by
  rw [map_mul, map_mul, ← star_map_algebraMap, hY]
  simp only [star_mul, hδ, mul_assoc]

variable (E n) in
omit [IsCMField E] in
/-- **Minkowski bases, by components.** There are compact sets `M₁ ⊆ GL_n(E_∞)` and
`M₂ ⊆ GL_n(𝔸_f)` such that every `(a, x)` has a rational basis `Y` with `Y ∈ a M₁ δ_e` for a dyadic
diagonal `δ_e` and `Y ∈ x M₂`. -/
private theorem exists_isCompact_forall_exists_map_eq :
    ∃ (M₁ : Set (GL n (InfiniteAdeleRing E))) (M₂ : Set (GL n 𝔸ᶠ[E])), IsCompact M₁ ∧
      IsCompact M₂ ∧ ∀ (a : GL n (InfiniteAdeleRing E)) (x : GL n 𝔸ᶠ[E]),
        ∃ (e : n → ℤ) (Y : GL n E), ∃ A₁ ∈ M₁, ∃ A₂ ∈ M₂,
          GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y =
            a * A₁ * (dyadicDiagonal E e).1 ∧
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y = x * A₂ := by
  obtain ⟨M, _, hM, h_basis⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem (K := E)
      (ι := n)
  let π := GeneralLinearGroup.prodEquiv n (InfiniteAdeleRing E) 𝔸ᶠ[E]
  have hπM : IsCompact (π '' M) := hM.image GeneralLinearGroup.continuous_prodEquiv
  refine ⟨Prod.fst '' (π '' M), Prod.snd '' (π '' M), hπM.image continuous_fst,
    hπM.image continuous_snd, fun a x ↦ ?_⟩
  let y₀ : GL n 𝔸[E] := π.symm (a, x)
  obtain ⟨e, Y, hY, -⟩ := h_basis y₀
  have h : (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y,
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y) = (a, x) * π (y₀⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y *
          (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ e i)⁻¹) * dyadicDiagonal E e := by
    have hYπ : π (GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y) =
        (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y,
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y) :=
      GeneralLinearGroup.prodEquiv_apply ..
    have hy₀ : π y₀ = (a, x) := π.apply_symm_apply _
    rw [map_mul, map_mul, map_inv, map_inv, hy₀, hYπ, dyadicDiagonal_def]
    simp only [π, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
  exact ⟨e, Y, _, ⟨_, ⟨_, hY, rfl⟩, rfl⟩, _, ⟨_, ⟨_, hY, rfl⟩, rfl⟩, congrArg Prod.fst h,
    (congrArg Prod.snd h).trans (by rw [Prod.snd_mul, Prod.snd_mul, dyadicDiagonal_snd, mul_one])⟩

omit [IsCMField E] in
/-- If `G = δ_e g₁ δ_e` over `E_∞` and `G = g₂` over `𝔸_f`, then `2_∞ ^ (-2 e i) G i i` is the adele
with components `g₁ i i` and `g₂ i i`. -/
private theorem coe_twoInf_zpow_mul_algebraMap_apply_self {G : GL n E} {e : n → ℤ}
    {g₁ : GL n (InfiniteAdeleRing E)} {g₂ : GL n 𝔸ᶠ[E]}
    (h₁ : GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) G =
      (dyadicDiagonal E e).1 * g₁ * (dyadicDiagonal E e).1)
    (h₂ : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) G = g₂) (i : n) :
    ((twoInf E ^ (-(2 * e i)) : 𝔸[E]ˣ) : 𝔸[E]) * algebraMap E 𝔸[E] ((G : Matrix n n E) i i) =
      ((g₁ : Matrix n n (InfiniteAdeleRing E)) i i, (g₂ : Matrix n n 𝔸ᶠ[E]) i i) := by
  have h1 := congrArg (fun g : GL n (InfiniteAdeleRing E) ↦
    (g : Matrix n n (InfiniteAdeleRing E)) i i) h₁
  have h2 := congrArg (fun g : GL n 𝔸ᶠ[E] ↦ (g : Matrix n n 𝔸ᶠ[E]) i i) h₂
  simp only [Units.val_mul, coe_dyadicDiagonal_fst, mul_diagonal, diagonal_mul,
    GeneralLinearGroup.val_map_apply, map_apply] at h1 h2
  rw [coe_twoInf_zpow]
  refine Prod.ext ?_ ?_
  · have h2e : algebraMap E (InfiniteAdeleRing E) (2 ^ (-(2 * e i))) *
        (algebraMap E (InfiniteAdeleRing E) (2 ^ e i) *
          algebraMap E (InfiniteAdeleRing E) (2 ^ e i)) = 1 := by
      rw [← map_mul, ← map_mul, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
        show -(2 * e i) + (e i + e i) = 0 by ring, zpow_zero, map_one]
    change algebraMap E (InfiniteAdeleRing E) (2 ^ (-(2 * e i))) *
      algebraMap E (InfiniteAdeleRing E) ((G : Matrix n n E) i i) = _
    rw [h1]
    linear_combination ((g₁ : Matrix n n (InfiniteAdeleRing E)) i i) * h2e
  · change 1 * algebraMap E 𝔸ᶠ[E] ((G : Matrix n n E) i i) = _
    rw [one_mul, h2]

omit [IsCMField E] in
/-- The profile `e` is bounded below when the diagonal entries of `G ∈ GL_n(E)` are not zero and
`G` lies in `δ_e G₁ δ_e` over `E_∞` and in `G₂` over `𝔸_f`, for compact sets `G₁` and `G₂`. -/
private theorem exists_forall_le_two_mul {G₁ : Set (GL n (InfiniteAdeleRing E))}
    {G₂ : Set (GL n 𝔸ᶠ[E])} (hG₁ : IsCompact G₁) (hG₂ : IsCompact G₂) :
    ∃ d : ℤ, ∀ (G : GL n E) (e : n → ℤ), ∀ g₁ ∈ G₁,
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) G =
        (dyadicDiagonal E e).1 * g₁ * (dyadicDiagonal E e).1 →
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) G ∈ G₂ →
      ∀ i, (G : Matrix n n E) i i ≠ 0 → d ≤ 2 * e i := by
  let B : Set 𝔸[E] := ⋃ i : n, (fun q : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E] ↦
    ((q.1 : Matrix n n (InfiniteAdeleRing E)) i i, (q.2 : Matrix n n 𝔸ᶠ[E]) i i)) '' (G₁ ×ˢ G₂)
  have hB : IsCompact B := isCompact_iUnion fun i ↦ (hG₁.prod hG₂).image
    (((Units.continuous_val.comp continuous_fst).matrix_elem i i).prodMk
      ((Units.continuous_val.comp continuous_snd).matrix_elem i i))
  obtain ⟨d, hd⟩ := exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem hB
  refine ⟨d, fun G e g₁ hg₁ h₁ h₂ i hi ↦ ?_⟩
  by_contra! hlt
  exact hi (hd _ hlt _ (Set.mem_iUnion.2
    ⟨i, (g₁, _), ⟨hg₁, h₂⟩, (coe_twoInf_zpow_mul_algebraMap_apply_self h₁ rfl i).symm⟩))

omit [IsCMField E] in
/-- For compact sets `G₁` and `G₂`, only finitely many matrices are inverses of a `G ∈ GL_n(E)` that
lies in `δ_e G₁ δ_e` over `E_∞`, for a profile `e` bounded below by `d / 2`, and in `G₂` over
`𝔸_f`. -/
private theorem finite_setOf_inv_of_mem {G₁ : Set (GL n (InfiniteAdeleRing E))}
    {G₂ : Set (GL n 𝔸ᶠ[E])} (hG₁ : IsCompact G₁) (hG₂ : IsCompact G₂) (d : ℤ) :
    {γ : Matrix n n E | ∃ (G : GL n E) (e : n → ℤ), (∀ i, d ≤ 2 * e i) ∧ (∃ g₁ ∈ G₁,
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) G =
        (dyadicDiagonal E e).1 * g₁ * (dyadicDiagonal E e).1) ∧
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) G ∈ G₂ ∧
      γ = ((G⁻¹ : GL n E) : Matrix n n E)}.Finite := by
  let Δ : Set (Matrix n n (InfiniteAdeleRing E)) :=
    (Set.univ.pi fun w : InfinitePlace E ↦
      Metric.closedBall (0 : w.Completion) (2 ^ (-(d / 2)))).matrix
  have hΔ : IsCompact Δ := (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix
  let D₁ := (fun q : (Matrix n n (InfiniteAdeleRing E) × GL n (InfiniteAdeleRing E)) ×
      Matrix n n (InfiniteAdeleRing E) ↦
    q.1.1 * ((q.1.2⁻¹ : GL n _) : Matrix n n (InfiniteAdeleRing E)) * q.2) '' ((Δ ×ˢ G₁) ×ˢ Δ)
  let D₂ := (fun q : GL n 𝔸ᶠ[E] ↦ ((q⁻¹ : GL n _) : Matrix n n 𝔸ᶠ[E])) '' G₂
  have hD : IsCompact (D₁ ×ˢ D₂) := by
    refine (((hΔ.prod hG₁).prod hΔ).image ?_).prod
      (hG₂.image (Units.continuous_val.comp continuous_inv))
    have : Continuous fun q : (Matrix n n (InfiniteAdeleRing E) × GL n (InfiniteAdeleRing E)) ×
        Matrix n n (InfiniteAdeleRing E) ↦
          ((q.1.2⁻¹ : GL n _) : Matrix n n (InfiniteAdeleRing E)) :=
      Units.continuous_val.comp (by fun_prop)
    fun_prop
  have h_fin : {γ : Matrix n n E | γ.map (algebraMap E (InfiniteAdeleRing E)) ∈ D₁ ∧
      γ.map (algebraMap E 𝔸ᶠ[E]) ∈ D₂}.Finite :=
    (finite_setOf_map_mem_of_isCompact
      (hD.image (Matrix.prodHomeomorph n n _ _).symm.continuous)).subset
        fun G hG ↦ ⟨(_, _), hG, Matrix.ext fun i j ↦ Prod.ext (by simp) (by simp)⟩
  refine h_fin.subset ?_
  rintro _ ⟨G, e, he, ⟨g₁, hg₁, h₁⟩, h₂, rfl⟩
  have hδ : (((dyadicDiagonal E e).1⁻¹ : GL n _) : Matrix n n (InfiniteAdeleRing E)) ∈ Δ := by
    intro i j w _
    rw [mem_closedBall_zero_iff]
    have h_entry := norm_coe_dyadicDiagonal_fst_apply_le (E := E) (-e) i j w
    rw [dyadicDiagonal_neg, Prod.fst_inv] at h_entry
    refine h_entry.trans (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) ?_)
    have := he i
    simp only [Pi.neg_apply]
    omega
  have h : GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) G⁻¹ =
      (dyadicDiagonal E e).1⁻¹ * g₁⁻¹ * (dyadicDiagonal E e).1⁻¹ := by
    rw [map_inv, h₁, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc]
  exact ⟨⟨((_, g₁), _), ⟨⟨hδ, hg₁⟩, hδ⟩, congrArg Units.val h.symm⟩, _, h₂,
    congrArg Units.val (map_inv (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])) G).symm⟩

/-- The Gram matrix `Y* β Y` of a matrix `β` that is positive definite at some complex embedding has
no zero on the diagonal. -/
private theorem star_mul_mul_apply_self_ne_zero {β : GL n E} {φ : E →+* ℂ}
    (hφ : ((β : Matrix n n E).map φ).PosDef) (Y : GL n E) (i : n) :
    ((star Y * β * Y : GL n E) : Matrix n n E) i i ≠ 0 := fun hzero ↦ by
  have hpos := ((Matrix.isUnit_map_iff φ _).2 Y.isUnit).posDef_star_left_conjugate_iff.2 hφ
  refine (hpos.diag_pos (i := i)).ne' ?_
  have hmap : ((star Y * β * Y : GL n E) : Matrix n n E).map φ =
      star ((Y : Matrix n n E).map φ) * (β : Matrix n n E).map φ * (Y : Matrix n n E).map φ := by
    simp only [Units.val_mul, Units.coe_star, Matrix.map_mul, star_eq_conjTranspose,
      conjTranspose_map φ fun e ↦ show φ (star e) = star (φ e) by
        simp [complexEmbedding_complexConj]]
  rw [← hmap, map_apply, hzero, map_zero]

/-- **Reduction of anisotropic frames.** There are a finite set `F` of rational matrices and a
compact set `C ⊆ GL_n(𝔸_f)` such that every frame for a matrix that is positive definite at some
complex embedding is `z y` with `z ∈ GL_n(E)` and `y ∈ C` a frame for a matrix in `F`. -/
theorem exists_finite_isCompact_forall_exists_isFrameFor (E n : Type*) [Field E] [NumberField E]
    [IsCMField E] [Fintype n] [DecidableEq n] :
    ∃ (F : Set (Matrix n n E)) (C : Set (GL n 𝔸ᶠ[E])), F.Finite ∧ IsCompact C ∧
      ∀ (β : Matrix n n E) (x : GL n 𝔸ᶠ[E]), IsFrameFor E β x →
        (∃ φ : E →+* ℂ, (β.map φ).PosDef) →
          ∃ (z : GL n E), ∃ γ ∈ F, ∃ y ∈ C, IsFrameFor E γ y ∧
            x = GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * y := by
  obtain ⟨M₁, M₂, hM₁, hM₂, h_basis⟩ := exists_isCompact_forall_exists_map_eq E n
  obtain ⟨T, hT, hεT⟩ := exists_isCompact_forall_scalar_zhatUnitsMap_mem E n
  -- the Gram matrices, scaled by the profile
  have hG₁ := (hM₁.prod (isCompact_unitarySubgroup_GL_infiniteAdeleRing (ι := n) E)).image
    (f := fun q ↦ star q.1 * q.2 * q.1) (by fun_prop)
  have hG₂ := (hM₂.prod hT).image (f := fun q ↦ star q.1 * q.2 * q.1) (by fun_prop)
  obtain ⟨d, hd⟩ := exists_forall_le_two_mul hG₁ hG₂
  refine ⟨_, (fun q : GL n 𝔸ᶠ[E] × GL n 𝔸ᶠ[E] ↦ star q.1 * q.2) '' (M₂ ×ˢ T),
    finite_setOf_inv_of_mem hG₁ hG₂ d, (hM₂.prod hT).image (by fun_prop), fun β₀ x hx ⟨φ, hφ⟩ ↦ ?_⟩
  -- `β₀` is hermitian and invertible
  obtain ⟨β, rfl⟩ : IsUnit β₀ := (Matrix.isUnit_map_iff φ _).1 hφ.isUnit
  have hherm : (β : Matrix n n E).IsHermitian :=
    Matrix.map_injective φ.injective ((conjTranspose_map φ fun e ↦ by
      simp [complexEmbedding_complexConj]).trans hφ.isHermitian)
  obtain ⟨a, ha⟩ := exists_star_mul_map_mul_mem_unitarySubgroup hherm
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 hx
  have hε' : star x * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) β * x =
      GeneralLinearGroup.scalar n (zhatUnitsMap E ε) := by
    refine Units.ext (hε.trans ?_)
    simp [smul_one_eq_diagonal, -coe_zhatUnitsMap]
  obtain ⟨e, Y, A₁, hA₁, A₂, hA₂, h₁, h₂⟩ := h_basis a x
  -- the Gram matrix `G = Y* β Y` over `E_∞` and over `𝔸_f`
  have hG₁' := map_star_mul_mul_eq (β := β) (star_dyadicDiagonal_fst e) h₁
  have hG₂' := map_star_mul_mul_eq (β := β) (star_one _) (h₂.trans (mul_one _).symm)
  rw [one_mul, mul_one, hε'] at hG₂'
  have hmem₂ := hG₂' ▸ Set.mem_image_of_mem (fun q : GL n 𝔸ᶠ[E] × GL n 𝔸ᶠ[E] ↦
    star q.1 * q.2 * q.1) (Set.mk_mem_prod hA₂ (hεT ε))
  have hmem₁ := Set.mem_image_of_mem (fun q : GL n (InfiniteAdeleRing E) ×
    GL n (InfiniteAdeleRing E) ↦ star q.1 * q.2 * q.1) (Set.mk_mem_prod hA₁ ha)
  -- `γ = G⁻¹`, for the frame `y = Z x` with `Z = Y* β`
  refine ⟨(star Y * β)⁻¹, _, ⟨star Y * β * Y, e, fun i ↦ hd _ e _ hmem₁ hG₁' hmem₂ i
    (star_mul_mul_apply_self_ne_zero hφ Y i), ⟨_, hmem₁, hG₁'⟩, hmem₂, rfl⟩,
    GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (star Y * β) * x,
    ⟨(A₂, _), ⟨hA₂, hεT ε⟩, ?_⟩, isFrameFor_map_mul_iff.2 ?_, by
      rw [map_inv, inv_mul_cancel_left]⟩
  · rw [← hε', map_mul, ← star_map_algebraMap, h₂]
    simp only [star_mul, mul_assoc]
  · have h : star (star Y * β) * (star Y * β * Y)⁻¹ * (star Y * β) = β := by
      simp only [star_mul, star_star, show star β = β from Units.ext hherm, _root_.mul_inv_rev]
      group
    have h' := congrArg Units.val h
    simp only [Units.val_mul, Units.coe_star] at h' ⊢
    rwa [h']

/-- A frame for `1` is a unitary similitude, with multiplier in `Ô_ℚ^×`. -/
theorem IsFrameFor.mem_unitarySimilitudes {g : GL n 𝔸ᶠ[E]} (hg : IsFrameFor E 1 g) :
    g ∈ unitarySimilitudes E n := by
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 hg
  exact mem_unitarySimilitudes_iff.2 ⟨1, one_pos, ε, by simpa using hε⟩

/-- **Finitely many classes of definite frames.** Let `V` be an open subgroup of `GL_n(𝔸_f)` and `K`
a subgroup containing every element of `V` that is a frame for `1`. The frames for matrices over `E`
that are positive definite at some complex embedding lie in finitely many double cosets
`GL_n(E) x K`. -/
theorem finite_doubleCosetMk_image_setOf_isFrameFor_posDef {V K : Subgroup (GL n 𝔸ᶠ[E])}
    (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E]))) (hK : ∀ g ∈ V, IsFrameFor E 1 g → g ∈ K) :
    (DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range K ''
      {x : GL n 𝔸ᶠ[E] | ∃ β : Matrix n n E, IsFrameFor E β x ∧
        ∃ φ : E →+* ℂ, (β.map φ).PosDef}).Finite := by
  obtain ⟨F, C, hF, hC, h_red⟩ := exists_finite_isCompact_forall_exists_isFrameFor E n
  -- the pairs of a matrix `γ ∈ F` and a coset `q` of `V` meeting `C`
  have h_fin := hF.prod (hC.finite_image_mk ⟨V, hV⟩)
  -- for each such pair choose a frame for `γ` in `q`, if there is one
  let r (p : Matrix n n E × (GL n 𝔸ᶠ[E] ⧸ V)) : GL n 𝔸ᶠ[E] :=
    Classical.epsilon fun y ↦ IsFrameFor E p.1 y ∧ (y : GL n 𝔸ᶠ[E] ⧸ V) = p.2
  refine (h_fin.image fun p ↦
    DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range K (r p)).subset ?_
  rintro _ ⟨x, ⟨β, hx, hpos⟩, rfl⟩
  obtain ⟨z, γ, hγ, y, hyC, hy, rfl⟩ := h_red β x hx hpos
  obtain ⟨hr, hrV⟩ : IsFrameFor E γ (r (γ, y)) ∧ (r (γ, y) : GL n 𝔸ᶠ[E] ⧸ V) = y :=
    Classical.epsilon_spec (p := fun y' ↦ IsFrameFor E γ y' ∧ (y' : GL n 𝔸ᶠ[E] ⧸ V) = y)
      ⟨y, hy, rfl⟩
  -- two frames for `γ` in one coset of `V` differ by a frame for `1` in `V`
  exact ⟨(γ, y), ⟨hγ, y, hyC, rfl⟩, (DoubleCoset.eq ..).2
    ⟨_, ⟨z, rfl⟩, (r (γ, y))⁻¹ * y, hK _ (QuotientGroup.eq.1 hrV) (hr.inv_mul hy), by
      simp [mul_assoc]⟩⟩

variable {Φ : CMType E} {φ₀ : Φ}

/-- **Finitely many classes of signed frames**: if the CM type `Φ` has an embedding other than the
base embedding `φ₀`, the signed frames lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for
every open subgroup `V` of `GL_n(𝔸_f)`. -/
theorem finite_doubleCosetMk_image_setOf_isSignedFrame [Nontrivial Φ]
    {V : Subgroup (GL n 𝔸ᶠ[E])} (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E]))) :
    (DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range
      (unitarySimilitudes E n ⊓ V) ''
        {x : GL n 𝔸ᶠ[E] | ∃ J : Matrix n n ℂ, IsSignedFrame Φ φ₀ x J}).Finite := by
  obtain ⟨φ, hφ⟩ := exists_ne φ₀
  refine (finite_doubleCosetMk_image_setOf_isFrameFor_posDef hV
    (K := unitarySimilitudes E n ⊓ V) fun g hg h ↦
      Subgroup.mem_inf.2 ⟨h.mem_unitarySimilitudes, hg⟩).subset (Set.image_mono ?_)
  rintro x ⟨J, hx⟩
  obtain ⟨β, hβ, -, hpos⟩ := isSignedFrame_iff.1 hx
  exact ⟨β, hβ, φ, hpos φ hφ⟩

/-- **Finitely many classes of definite frames at a level**: the frames `x` for which `(x, 1)` is a
signed frame lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for every open subgroup `V` of
`GL_n(𝔸_f)`. No condition on the CM type is needed. -/
theorem finite_doubleCosetMk_image_setOf_isSignedFrame_one {V : Subgroup (GL n 𝔸ᶠ[E])}
    (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E]))) :
    (DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range
      (unitarySimilitudes E n ⊓ V) '' {x : GL n 𝔸ᶠ[E] | IsSignedFrame Φ φ₀ x 1}).Finite := by
  refine (finite_doubleCosetMk_image_setOf_isFrameFor_posDef hV
    (K := unitarySimilitudes E n ⊓ V) fun g hg h ↦
      Subgroup.mem_inf.2 ⟨h.mem_unitarySimilitudes, hg⟩).subset (Set.image_mono ?_)
  intro x hx
  obtain ⟨β, hβ, h₀, -⟩ := isSignedFrame_iff.1 hx
  exact ⟨β, hβ, φ₀, by simpa using h₀⟩

end TauCeti
