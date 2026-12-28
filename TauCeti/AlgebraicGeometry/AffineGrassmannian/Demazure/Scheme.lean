/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Demazure.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Projective

import TauCeti.AlgebraicGeometry.Scheme.OverPoints

/-!
# The Demazure resolution as a projective scheme

Let `R` be a commutative ring and `μ : Fin n → ℕ`. This file shows that the Demazure resolution
`D_μ` of the bounded piece `Gr_{≤μ}` of the loop Grassmannian of `GL_n`
(`TauCeti.AffineGrassmannian.demazureResolution`) is represented by a scheme
`TauCeti.AffineGrassmannian.demazureScheme R n μ` that is projective over `Spec R`, and that its map
to the lattices is a proper morphism of schemes. The base ring `R` and the test algebras are
arbitrary, in particular possibly nonreduced.

Let `N` be the largest part of `μ`. All the lattices of a chain `A⟦X⟧ⁿ = L 0 ⊇ L 1 ⊇ ⋯` of type `μ`
lie between `X ^ N A⟦X⟧ⁿ` and `X ^ (-N) A⟦X⟧ⁿ`, so they are points of Grassmannians of the window
`X ^ (-N) R⟦X⟧ⁿ ⧸ X ^ N R⟦X⟧ⁿ`. The conditions `X ^ N (X ^ (-N) A⟦X⟧ⁿ) ⊆ L 0`, `L (i + 1) ⊆ L i` and
`X L i ⊆ L (i + 1)` on such points are the transition conditions of a
`TauCeti.AlgebraicGeometry.transitionScheme`, which is projective. The first condition and the rank
of `L 0` force `L 0 = A⟦X⟧ⁿ`, and the quotients `L i ⧸ L (i + 1)` are automatically projective over
`A` (`TauCeti.ProjectiveLattice.finite_projective_relQuotient`), so the points of this scheme are
the chains of type `μ`.

Over a field `k`, a lattice of pole order at most `N` lies in `Gr_{≤μ}` exactly when its point in
the chart `TauCeti.AffineGrassmannian.latticeChart R n N` is the image of a `k`-point of `D_μ`.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureScheme R n μ`: the scheme `D_μ` over `Spec R`.
* `TauCeti.AffineGrassmannian.demazureSchemeEquiv`: the chains of type `μ` over `A` are the
  morphisms `Spec A ⟶ D_μ` over `Spec R`.
* `TauCeti.AffineGrassmannian.demazureResolutionIso`: the functor `D_μ` is the functor of points of
  the scheme.
* `TauCeti.AffineGrassmannian.demazureSchemeToLatticeChart`: the morphism from `D_μ` to the chart of
  lattices of pole order at most `N`, which sends a chain to its last member.

## Main results

* `TauCeti.AffineGrassmannian.isProjectiveOver_demazureScheme`: the scheme `D_μ` is projective.
* `TauCeti.AffineGrassmannian.isProper_demazureSchemeToLatticeChart_left`: the morphism to the chart
  is proper.
* `TauCeti.AffineGrassmannian.mem_schubertLatticeSubfunctor_iff_exists_comp_eq`: over a field, the
  points of `Gr_{≤μ}` are the images of the points of `D_μ`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, for the resolution in mixed characteristic, whose construction is followed
  here with `A⟦X⟧` in place of the Witt vectors.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1–2.
-/

public section

open CategoryTheory AlgebraicGeometry Finset Module.Grassmannian TauCeti.HahnModule
open TauCeti.AlgebraicGeometry
open scoped LaurentSeries Module.Grassmannian PowerSeries TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {R : Type u} [CommRing R] {n N : ℕ} {μ : Fin n → ℕ}

section Family

variable {A : Type u} [CommRing A]

variable (n N A) in
/-- The lattice `X ^ (-N) A⟦X⟧ⁿ`. -/
private noncomputable abbrev windowLattice : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) :=
  diagonal (fun _ ↦ -(N : ℤ)) (IsLocalization.Away.algebraMap_isUnit PowerSeries.X)

private theorem toSubmodule_windowLattice :
    (windowLattice n N A).toSubmodule = LaurentSeries.piLattice A (Fin n) (-(N : ℤ)) :=
  toSubmodule_diagonal _ _

private theorem isBounded_windowLattice : (windowLattice n N A).IsBounded N := by
  rw [isBounded_iff, toSubmodule_windowLattice]
  exact ⟨LaurentSeries.piLattice_antitone (by omega), le_rfl⟩

/-- The rank of `X ^ (-N) A⟦X⟧ⁿ ⧸ A⟦X⟧ⁿ`. -/
private theorem rankAtStalk_relQuotient_windowLattice_standard (𝔭 : PrimeSpectrum A) :
    Module.rankAtStalk (R := A)
      (RelQuotient (windowLattice n N A) (standard A⟦X⟧ A⸨X⸩ (Fin n))) 𝔭 = N * n := by
  rw [← diagonal_zero (IsLocalization.Away.algebraMap_isUnit PowerSeries.X)]
  exact (rankAtStalk_relQuotient_diagonal_const (-(N : ℤ)) 0 𝔭).trans (by simp)

private theorem standard_le_windowLattice :
    standard A⟦X⟧ A⸨X⸩ (Fin n) ≤ windowLattice n N A := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_windowLattice,
    toSubmodule_standard_eq_piLattice_zero]
  exact LaurentSeries.piLattice_antitone (by omega)

variable (N μ) in
/-- The ranks of the quotients of `X ^ (-N) A⟦X⟧ⁿ` by the lattices of a family. -/
private def familyRank : Fin (N + 2) → ℕ :=
  Fin.cons 0 fun i ↦ N * n + ∑ j, min i.val (μ j)

/-- The family `X ^ (-N) A⟦X⟧ⁿ, L 0, …, L N` of a chain `L`. -/
private noncomputable def latticeFamily (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    Fin (N + 2) → {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N} :=
  Fin.cons ⟨windowLattice n N A, isBounded_windowLattice⟩ fun i ↦
    ⟨x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i, x.isBounded_stepLattice hμ i⟩

private theorem rankAtStalk_latticeFamily (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : Fin (N + 2)) (𝔭 : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (RelQuotient (windowLattice n N A) (latticeFamily hμ x i).val) 𝔭 =
      familyRank N μ i := by
  cases i using Fin.cases with
  | zero => exact congrFun ((rankAtStalk_relQuotient_eq_zero_iff le_rfl).2 rfl) 𝔭
  | succ i =>
    have hle : x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i ≤
        standard A⟦X⟧ A⸨X⸩ (Fin n) :=
      toSubmodule_le_toSubmodule.1 ((x.toSubmodule_stepLattice _ i).trans_le (x.step_le i))
    refine (congrFun (rankAtStalk_relQuotient_eq_add standard_le_windowLattice hle) 𝔭).trans ?_
    rw [Pi.add_apply, x.rankAtStalk_relQuotient_stepLattice,
      rankAtStalk_relQuotient_windowLattice_standard, add_comm, familyRank, Fin.cons_succ]

/-- The transitions of a chain, `X ^ N`, `1` and `X`, impose `X ^ N (X ^ (-N) A⟦X⟧ⁿ) ⊆ L 0`,
`L (i + 1) ⊆ L i` and `X L i ⊆ L (i + 1)` on a family `X ^ (-N) A⟦X⟧ⁿ, L 0, …, L N`. The indices of
the lattices `L i` are cut off at `N`. This is the source of a transition. -/
private def transitionSource (N : ℕ) : Unit ⊕ ℕ ⊕ ℕ → Fin (N + 2) :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ (Fin.clamp (i + 1) N).succ) fun i ↦ (Fin.clamp i N).succ)

/-- The target of a transition of `transitionSource`. -/
private def transitionTarget (N : ℕ) : Unit ⊕ ℕ ⊕ ℕ → Fin (N + 2) :=
  Sum.elim (fun _ ↦ (Fin.clamp 0 N).succ)
    (Sum.elim (fun i ↦ (Fin.clamp i N).succ) fun i ↦ (Fin.clamp (i + 1) N).succ)

/-- The power of `X` by which a transition of `transitionSource` multiplies. -/
private def transitionExponent (N : ℕ) : Unit ⊕ ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun _ ↦ N) (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)

private theorem clamp_val (i : Fin (N + 1)) : Fin.clamp i N = i :=
  Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

/-- The lattice of index `i` in a family, for all natural numbers `i`. -/
private theorem coe_latticeFamily_clamp (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : ℕ) :
    (latticeFamily hμ x (Fin.clamp i N).succ).val =
      x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i := by
  refine toSubmodule_injective ?_
  simp only [latticeFamily, Fin.cons_succ, x.toSubmodule_stepLattice]
  rcases le_total i N with hi | hi
  · simp [hi]
  · simp [hi, x.step_eq_of_forall_le hμ, x.step_eq_of_forall_le fun j ↦ (hμ j).trans hi]

private theorem latticeFamily_transition (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (a : Unit ⊕ ℕ ⊕ ℕ) :
    ∀ v ∈ (latticeFamily hμ x (transitionSource N a)).val,
      (PowerSeries.X ^ transitionExponent N a : A⟦X⟧) • v ∈
        (latticeFamily hμ x (transitionTarget N a)).val := by
  rcases a with _ | i | i <;> intro v hv <;>
    simp only [transitionSource, transitionTarget, transitionExponent, Sum.elim_inl, Sum.elim_inr,
      coe_latticeFamily_clamp, DemazureSublattice.mem_stepLattice, pow_zero, one_smul,
      pow_one] at hv ⊢
  · rw [x.step_zero, toSubmodule_standard_eq_piLattice_zero]
    simpa using LaurentSeries.X_pow_smul_mem_piLattice (-(N : ℤ)) N
      (toSubmodule_windowLattice.le (mem_toSubmodule.2 hv))
  · exact x.step_antitone i.le_succ hv
  · exact x.smul_step_le i (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hv)

/-- Every family of bounded lattices that satisfies the transition conditions and has the prescribed
colengths is the family of a chain of type `μ`. -/
private theorem exists_latticeFamily_eq (hμ : ∀ j, μ j ≤ N)
    (Λ : Fin (N + 2) → {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N})
    (hT : ∀ a, ∀ v ∈ (Λ (transitionSource N a)).val,
      (PowerSeries.X ^ transitionExponent N a : A⟦X⟧) • v ∈ (Λ (transitionTarget N a)).val)
    (hrank : ∀ i 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice n N A) (Λ i).val) 𝔭 =
      familyRank N μ i) :
    ∃ x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n)),
      latticeFamily hμ x = Λ := by
  have hwindow (i : Fin (N + 2)) : (Λ i).val ≤ windowLattice n N A := by
    rw [← toSubmodule_le_toSubmodule, toSubmodule_windowLattice]
    exact (isBounded_iff.1 (Λ i).property).2
  have h₀ : (Λ 0).val = windowLattice n N A :=
    ((rankAtStalk_relQuotient_eq_zero_iff (hwindow 0)).1 (funext (hrank 0))).symm
  let L (i : ℕ) := (Λ (Fin.clamp i N).succ).val
  have hLrank (i : ℕ) (𝔭 : PrimeSpectrum A) : Module.rankAtStalk (R := A)
      (RelQuotient (windowLattice n N A) (L i)) 𝔭 = N * n + ∑ j, min i (μ j) := by
    rw [hrank, familyRank, Fin.cons_succ]
    simp only [Fin.clamp, min_assoc, min_eq_right (hμ _)]
  have hL (i : ℕ) : L (i + 1) ≤ L i := fun v hv ↦ by
    simpa [transitionExponent, transitionTarget] using hT (.inr (.inl i)) v hv
  have hX (i : ℕ) : ∀ v ∈ L i, (PowerSeries.X : A⟦X⟧) • v ∈ L (i + 1) := fun v hv ↦ by
    simpa [transitionExponent, transitionTarget] using hT (.inr (.inr i)) v hv
  have hle : standard A⟦X⟧ A⸨X⸩ (Fin n) ≤ L 0 := by
    rw [← toSubmodule_le_toSubmodule, toSubmodule_standard_eq_piLattice_zero]
    have := (LaurentSeries.forall_mem_piLattice_X_pow_smul_mem_iff (-(N : ℤ)) N).1 fun v hv ↦
      mem_toSubmodule.2 (hT (.inl ()) v (h₀ ▸ mem_toSubmodule.1 (toSubmodule_windowLattice.ge hv)))
    simpa [transitionTarget] using this
  have hstd : L 0 = standard A⟦X⟧ A⸨X⸩ (Fin n) := by
    refine (rankAtStalk_relQuotient_eq_zero_iff hle).1 (funext fun 𝔭 ↦ ?_)
    have := congrFun (rankAtStalk_relQuotient_eq_add (hwindow _) hle) 𝔭
    rw [Pi.add_apply, hLrank, rankAtStalk_relQuotient_windowLattice_standard] at this
    simpa using this
  have hcolength (i : ℕ) (𝔭 : PrimeSpectrum A) : Module.rankAtStalk (R := A)
      (RelQuotient (standard A⟦X⟧ A⸨X⸩ (Fin n)) (L i)) 𝔭 = ∑ j, min i (μ j) := by
    have := congrFun (rankAtStalk_relQuotient_eq_add (standard_le_windowLattice (N := N))
      (hstd ▸ antitone_nat_of_succ_le hL i.zero_le : L i ≤ standard A⟦X⟧ A⸨X⸩ (Fin n))) 𝔭
    rw [Pi.add_apply, hLrank, rankAtStalk_relQuotient_windowLattice_standard, add_comm] at this
    exact (Nat.add_right_cancel this).symm
  refine ⟨DemazureSublattice.ofLattices L hstd hL hX hcolength,
    funext fun i ↦ Subtype.ext ?_⟩
  cases i using Fin.cases with
  | zero => exact h₀.symm
  | succ i =>
    refine (DemazureSublattice.stepLattice_ofLattices L hstd hL hX hcolength i).trans ?_
    simp only [L]
    rw [clamp_val]

variable [Algebra R A]

variable (R) in
/-- The point of a Grassmannian of the window `X ^ (-N) R⟦X⟧ⁿ ⧸ X ^ N R⟦X⟧ⁿ` given by a bounded
lattice of constant colength in `X ^ (-N) A⟦X⟧ⁿ`. -/
private noncomputable def latticePoint {r : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N})
    (h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice n N A) Λ.val) 𝔭 = r) :
    G(r, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A) where
  toSubmodule := (boundedTensorEquiv R A (Fin n) N Λ).val
  finite_quotient := (boundedTensorEquiv R A (Fin n) N Λ).property.1
  projective_quotient := (boundedTensorEquiv R A (Fin n) N Λ).property.2.1
  rankAtStalk_eq 𝔭 := (congrFun (rankAtStalk_quotient_boundedTensorEquiv A Λ) 𝔭).trans (h 𝔭)

variable (R n N μ) in
/-- The scheme of families `X ^ (-N) A⟦X⟧ⁿ, L 0, …, L N`. -/
private noncomputable abbrev familyScheme : Over (Spec (.of R)) :=
  transitionScheme R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N) (familyRank N μ)
    (transitionSource N) (transitionTarget N)
    fun a ↦ latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N ^ transitionExponent N a

variable (R) in
/-- The compatible family of points of Grassmannians given by a chain. -/
private noncomputable def pointFamily (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    {P : ∀ i, G(familyRank N μ i, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A) //
      ∀ a, (P (transitionSource N a)).toSubmodule.map
          ((latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N ^ transitionExponent N a).baseChange
            A) ≤ (P (transitionTarget N a)).toSubmodule} :=
  ⟨fun i ↦ latticePoint R (latticeFamily hμ x i) (rankAtStalk_latticeFamily hμ x i),
    fun a ↦ (map_shift_pow_boundedTensorEquiv_le_iff A _).2 (latticeFamily_transition hμ x a)⟩

private theorem pointFamily_injective (hμ : ∀ j, μ j ≤ N) :
    Function.Injective (pointFamily (A := A) (n := n) R hμ) := by
  intro x y h
  refine DemazureSublattice.ext_stepLattice (PowerSeries.X_mem_nonZeroDivisors A) fun i ↦ ?_
  rw [← coe_latticeFamily_clamp hμ, ← coe_latticeFamily_clamp hμ]
  exact congrArg Subtype.val ((boundedTensorEquiv R A (Fin n) N).injective (Subtype.ext
    (congrArg Module.Grassmannian.toSubmodule (congrFun (congrArg Subtype.val h) _))))

/-- The members of a compatible family of points of Grassmannians are stable under the truncated
multiplication by `X`, since `X L i ⊆ L (i + 1) ⊆ L i`. -/
private theorem toSubmodule_mem_invtSubmodule
    (P : {P : ∀ i, G(familyRank N μ i, A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N; A) //
      ∀ a, (P (transitionSource N a)).toSubmodule.map
          ((latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N ^ transitionExponent N a).baseChange
            A) ≤ (P (transitionTarget N a)).toSubmodule}) (i : Fin (N + 2)) :
    (P.val i).toSubmodule ∈ Module.End.invtSubmodule
      ((latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N).baseChange A) := by
  rw [Module.End.mem_invtSubmodule_iff_map_le]
  cases i using Fin.cases with
  | zero => exact le_top.trans (toSubmodule_eq_top_zero (P.val 0)).ge
  | succ i =>
    have h₁ := P.property (.inr (.inr i))
    have h₀ := P.property (.inr (.inl i))
    simp only [transitionSource, transitionTarget, transitionExponent, Sum.elim_inl, Sum.elim_inr,
      pow_one, pow_zero, Module.End.one_eq_id, LinearMap.baseChange_id, Submodule.map_id] at h₀ h₁
    rw [clamp_val] at h₀ h₁
    exact h₁.trans h₀

private theorem pointFamily_surjective (hμ : ∀ j, μ j ≤ N) :
    Function.Surjective (pointFamily (A := A) (n := n) R hμ) := by
  intro P
  let Λ (i : Fin (N + 2)) := (boundedTensorEquiv R A (Fin n) N).symm
    ⟨(P.val i).toSubmodule, (P.val i).finite_quotient, (P.val i).projective_quotient,
      toSubmodule_mem_invtSubmodule P i⟩
  have hΛ (i : Fin (N + 2)) : (boundedTensorEquiv R A (Fin n) N (Λ i)).val =
      (P.val i).toSubmodule :=
    congrArg Subtype.val ((boundedTensorEquiv R A (Fin n) N).apply_symm_apply _)
  obtain ⟨x, hx⟩ := exists_latticeFamily_eq hμ Λ
    (fun a ↦ (map_shift_pow_boundedTensorEquiv_le_iff A _).1 (by
      rw [hΛ, hΛ]; exact P.property a))
    fun i 𝔭 ↦ by
      rw [← rankAtStalk_quotient_boundedTensorEquiv (R := R), hΛ, (P.val i).rankAtStalk_eq]
  refine ⟨x, Subtype.ext (funext fun i ↦ Module.Grassmannian.ext ?_)⟩
  exact (congrArg (fun Λ ↦ (boundedTensorEquiv R A (Fin n) N Λ).val) (congrFun hx i)).trans (hΛ i)

variable (R) in
/-- The chains of type `μ` over `A` are the points of the scheme of families, for a bound `N` of the
parts of `μ`. -/
private noncomputable def familySchemeEquiv (hμ : ∀ j, μ j ≤ N) :
    DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n)) ≃
      {f : Spec (.of A) ⟶ (familyScheme R n N μ).left //
        f ≫ (familyScheme R n N μ).hom = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  ((Equiv.ofBijective (pointFamily R hμ)
      ⟨pointFamily_injective hμ, pointFamily_surjective hμ⟩).trans
    transitionSchemeHomEquiv.symm).trans (SchemePointTopology.overHomEquiv A (familyScheme R n N μ))

private theorem familySchemeEquiv_comp_π (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : Fin (N + 2)) :
    (familySchemeEquiv R hμ x).val ≫ transitionSchemeπ R _ _ _ _ _ i =
      toSchemeHom (latticePoint R (latticeFamily hμ x i) (rankAtStalk_latticeFamily hμ x i)) := by
  rw [familySchemeEquiv, Equiv.trans_apply, Equiv.trans_apply,
    SchemePointTopology.overHomEquiv_apply_val]
  exact transitionSchemeHomEquiv_symm_apply_π (pointFamily R hμ x) i

end Family

section BaseChange

variable {A B : CommAlgCat.{u} R} (f : A ⟶ B)

attribute [local instance] ProjectiveLattice.instAlgebraPowerSeries
  ProjectiveLattice.instAlgebraLaurentSeries
  ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

private theorem latticeFamily_demazureMap (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : Fin (N + 2)) :
    (latticeFamily hμ (demazureMap f x) i).val = latticeMap n f (latticeFamily hμ x i).val := by
  cases i using Fin.cases with
  | zero => exact (latticeMap_diagonal n f _).symm
  | succ i => exact stepLattice_demazureMap f x i

/-- The Grassmannian point of a base change is the base change of the Grassmannian point. -/
private theorem latticePoint_latticeMap {r : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N})
    (Λ' : {Λ : ProjectiveLattice B⟦X⟧ B⸨X⸩ (Fin n → B⸨X⸩) // Λ.IsBounded N})
    (hΛ : Λ'.val = latticeMap n f Λ.val)
    (h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice n N A) Λ.val) 𝔭 = r)
    (h' : ∀ 𝔭, Module.rankAtStalk (R := B) (RelQuotient (windowLattice n N B) Λ'.val) 𝔭 = r) :
    latticePoint R Λ' h' = map f.hom (latticePoint R Λ h) := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
  obtain rfl : Λ' = ⟨Λ.val.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
      (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩)), Λ.property.baseChange⟩ :=
    Subtype.ext (hΛ.trans (latticeMap_eq_baseChange n f Λ.val))
  exact Module.Grassmannian.ext ((boundedTensorEquiv_baseChange A Λ).trans
    (map_toSubmodule f.hom (latticePoint R Λ h)).symm)

private theorem familySchemeEquiv_demazureMap (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (familySchemeEquiv R hμ (demazureMap f x)).val =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (familySchemeEquiv R hμ x).val := by
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [(familySchemeEquiv R hμ (demazureMap f x)).property, Category.assoc,
      (familySchemeEquiv R hμ x).property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.hom.comp_algebraMap.symm
  · rw [Category.assoc, familySchemeEquiv_comp_π, familySchemeEquiv_comp_π,
      latticePoint_latticeMap f _ _ (latticeFamily_demazureMap f hμ x i)]
    exact toSchemeHom_map _ _

end BaseChange

variable (R n μ) in
/-- **The Demazure resolution as a scheme.** The scheme over `Spec R` whose points over an
`R`-algebra `A` are the chains of lattices of type `μ` that start at `A⟦X⟧ⁿ`
(`TauCeti.AffineGrassmannian.demazureSchemeEquiv`). -/
noncomputable def demazureScheme : Over (Spec (.of R)) :=
  familyScheme R n (univ.sup μ) μ

/-- **The Demazure resolution is projective** over the coefficient ring. -/
instance isProjectiveOver_demazureScheme : (demazureScheme R n μ).left.IsProjectiveOver R :=
  inferInstanceAs ((familyScheme R n (univ.sup μ) μ).left.IsProjectiveOver R)

variable (R) in
/-- **The points of the Demazure scheme.** For every commutative `R`-algebra `A`, the chains of
lattices of type `μ` that start at `A⟦X⟧ⁿ` correspond to the morphisms `Spec A ⟶ D_μ` over
`Spec R`. -/
noncomputable def demazureSchemeEquiv (A : Type u) [CommRing A] [Algebra R A] :
    DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n)) ≃
      {f : Spec (.of A) ⟶ (demazureScheme R n μ).left //
        f ≫ (demazureScheme R n μ).hom = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  familySchemeEquiv R fun j ↦ le_sup (mem_univ j)

/-- **Naturality of the points of the Demazure scheme.** The point of the base change of a chain
along `f : A ⟶ B` is the composite of the point of the chain with `Spec B ⟶ Spec A`. -/
theorem demazureSchemeEquiv_demazureMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (demazureSchemeEquiv R B (demazureMap f x)).val =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (demazureSchemeEquiv R A x).val :=
  familySchemeEquiv_demazureMap f _ x

variable (R n μ) in
/-- **The Demazure resolution is representable.** The functor `D_μ` is the functor of points of the
scheme `demazureScheme R n μ` over `Spec R`. -/
noncomputable def demazureResolutionIso :
    demazureResolution R n μ ≅
      opOp (CommAlgCat.{u} R) ⋙ (CommAlgCat.pointsFunctor R).obj (demazureScheme R n μ) :=
  CommAlgCat.isoPointsFunctorOfEquiv _ (fun A ↦ demazureSchemeEquiv R A)
    fun f x ↦ demazureSchemeEquiv_demazureMap f x

/-- The morphism of schemes underlying the point of a chain is given by `demazureSchemeEquiv`. -/
@[simp]
theorem demazureResolutionIso_hom_app_left {A : CommAlgCat.{u} R}
    (x : (demazureResolution R n μ).obj A) :
    dsimp% Over.Hom.left ((demazureResolutionIso R n μ).hom.app A x) =
      (demazureSchemeEquiv R A x).val :=
  CommAlgCat.isoPointsFunctorOfEquiv_hom_app_left _ _ _ x

/-- The chain of a point of the Demazure scheme is given by the inverse of `demazureSchemeEquiv`. -/
@[simp]
theorem demazureResolutionIso_inv_app {A : CommAlgCat.{u} R}
    (x : (algSpec (.of R)).obj (.op A) ⟶ demazureScheme R n μ) :
    dsimp% (demazureResolutionIso R n μ).inv.app A x =
      (demazureSchemeEquiv R A).symm ⟨x.left, Over.w x⟩ :=
  CommAlgCat.isoPointsFunctorOfEquiv_inv_app _ _ _ x

variable (R n μ) in
/-- **The map from the Demazure resolution to the lattices, as a morphism of schemes.** The morphism
over `Spec R` from `D_μ` to the chart of lattices of pole order at most the largest part of `μ` that
sends a chain to its last member. -/
noncomputable def demazureSchemeToLatticeChart :
    demazureScheme R n μ ⟶ Over.mk (latticeChartToSpec R n (univ.sup μ)) :=
  (CommAlgCat.algebraPointsFunctor R).preimage <|
    (demazureResolutionIso R n μ).inv ≫ demazureResolutionToBounded R n μ ≫
      (boundedLatticeSubfunctorIso R n (univ.sup μ)).hom

variable (R n μ) in
/-- On functors of points, the morphism to the chart is the map `demazureResolutionToBounded`. -/
@[reassoc]
theorem demazureResolutionIso_hom_comp_map_demazureSchemeToLatticeChart :
    (demazureResolutionIso R n μ).hom ≫
        (CommAlgCat.algebraPointsFunctor R).map (demazureSchemeToLatticeChart R n μ) =
      demazureResolutionToBounded R n μ ≫ (boundedLatticeSubfunctorIso R n (univ.sup μ)).hom := by
  rw [demazureSchemeToLatticeChart, Functor.map_preimage, Iso.hom_inv_id_assoc]

/-- **The morphism to the chart on points.** The point of a chain goes to the point of its last
member. -/
@[reassoc (attr := simp)]
theorem demazureSchemeEquiv_comp_demazureSchemeToLatticeChart {A : Type u} [CommRing A]
    [Algebra R A]
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (demazureSchemeEquiv R A x).val ≫ (demazureSchemeToLatticeChart R n μ).left =
      (latticeChartEquiv R n (univ.sup μ) A
        ⟨x.lattice, x.isBounded_lattice fun j ↦ le_sup (mem_univ j)⟩).val := by
  have h := congrArg Over.Hom.left (ConcreteCategory.congr_hom (NatTrans.congr_app
    (demazureResolutionIso_hom_comp_map_demazureSchemeToLatticeChart R n μ) (.of R A)) x)
  have hx : (demazureResolutionToBounded R n μ).app (.of R A) x =
      ⟨x.lattice, x.isBounded_lattice fun j ↦ le_sup (mem_univ j)⟩ :=
    Subtype.ext (coe_demazureResolutionToBounded_app_apply (A := .of R A) x)
  exact (congrArg (· ≫ _) (demazureResolutionIso_hom_app_left (A := .of R A) x).symm).trans <|
    h.trans <| (boundedLatticeSubfunctorIso_hom_app_left (A := .of R A) _).trans <|
      congrArg (fun Λ ↦ (latticeChartEquiv R n (univ.sup μ) A Λ).val) hx

/-- The morphism from the Demazure resolution to the chart of lattices is proper. -/
instance isProper_demazureSchemeToLatticeChart_left :
    IsProper (demazureSchemeToLatticeChart R n μ).left := by
  have h := Over.w (demazureSchemeToLatticeChart R n μ)
  have : IsProper
      ((demazureSchemeToLatticeChart R n μ).left ≫ latticeChartToSpec R n (univ.sup μ)) :=
    h ▸ Scheme.IsProjectiveOver.isProper R (X := (demazureScheme R n μ).left)
  have : IsProper (latticeChartToSpec R n (univ.sup μ)) := by
    rw [latticeChartToSpec, ← over_schemeStableLocusCoproduct]
    exact Scheme.IsProjectiveOver.isProper R
  exact IsProper.of_comp _ (latticeChartToSpec R n (univ.sup μ))

/-- **The bounded piece is the image of the Demazure resolution.** Over a field `k`, a lattice of
pole order at most the largest part of `μ` lies in `Gr_{≤μ}` exactly when its point in the chart is
the image of a point of `D_μ` over `k`. -/
theorem mem_schubertLatticeSubfunctor_iff_exists_comp_eq {k : Type u}
    [Field k] [Algebra R k]
    (Λ : {Λ : ProjectiveLattice k⟦X⟧ k⸨X⸩ (Fin n → k⸨X⸩) // Λ.IsBounded (univ.sup μ)}) :
    Λ.val ∈ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).obj (.of R k) ↔
      ∃ g : Spec (.of k) ⟶ (demazureScheme R n μ).left,
        g ≫ (demazureSchemeToLatticeChart R n μ).left =
          (latticeChartEquiv R n (univ.sup μ) k Λ).val := by
  refine mem_schubertLatticeSubfunctor_iff_exists_lattice_eq.trans ⟨fun ⟨x, hx⟩ ↦
    ⟨(demazureSchemeEquiv R k x).val, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [demazureSchemeEquiv_comp_demazureSchemeToLatticeChart]
    exact congrArg (fun Λ ↦ (latticeChartEquiv R n (univ.sup μ) k Λ).val) (Subtype.ext hx)
  · have hg' : g ≫ (demazureScheme R n μ).hom = Spec.map (CommRingCat.ofHom (algebraMap R k)) := by
      rw [← Over.w (demazureSchemeToLatticeChart R n μ), reassoc_of% hg]
      exact (latticeChartEquiv R n (univ.sup μ) k Λ).property
    obtain ⟨x, hx⟩ := (demazureSchemeEquiv R k).surjective ⟨g, hg'⟩
    obtain rfl : (demazureSchemeEquiv R k x).val = g := congrArg Subtype.val hx
    rw [demazureSchemeEquiv_comp_demazureSchemeToLatticeChart] at hg
    exact ⟨x, congrArg Subtype.val ((latticeChartEquiv R n _ k).injective (Subtype.ext hg))⟩

end TauCeti.AffineGrassmannian
