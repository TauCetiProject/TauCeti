/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Demazure.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Projective

import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.CategoryTheory.Limits.MorphismProperty
import TauCeti.Order.Fin.Clamp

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
* `TauCeti.AffineGrassmannian.demazureSchemeStepToLatticeChart`: the morphism from `D_μ` to a chart
  that sends a chain to its `i`-th member; `TauCeti.AffineGrassmannian.demazureSchemeStep`: the
  underlying morphism of schemes for the chart of pole order at most `N`.
* `TauCeti.AffineGrassmannian.demazureSchemeChain`: the chain of lattices over an affine open of
  `D_μ`, compatible with restriction (`TauCeti.AffineGrassmannian.demazureMap_demazureSchemeChain`).

## Main results

* `TauCeti.AffineGrassmannian.isProjectiveOver_demazureScheme`: the scheme `D_μ` is projective;
  `TauCeti.AffineGrassmannian.isProper_demazureScheme_hom`: its structure morphism is proper.
* `TauCeti.AffineGrassmannian.isProper_demazureSchemeToLatticeChart_left`: the morphism to the chart
  is proper.
* `TauCeti.AffineGrassmannian.isClosedImmersion_lift_demazureSchemeStepToLatticeChart`: the members
  `L 1, …, L N` of the chain embed `D_μ` as a closed subscheme into a product of `N` charts.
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

variable (N μ) in
/-- The ranks of the quotients of `X ^ (-N) A⟦X⟧ⁿ` by the lattices of a family. -/
private def familyRank : Fin (N + 2) → ℕ :=
  Fin.cons 0 fun i ↦ N * n + ∑ j, min i.val (μ j)

@[simp]
private theorem familyRank_zero : familyRank N μ 0 = 0 :=
  Fin.cons_zero ..

@[simp]
private theorem familyRank_succ (i : Fin (N + 1)) :
    familyRank N μ i.succ = N * n + ∑ j, min i.val (μ j) :=
  Fin.cons_succ ..

/-- The family `X ^ (-N) A⟦X⟧ⁿ, L 0, …, L N` of a chain `L`. -/
private noncomputable def latticeFamily (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    Fin (N + 2) → {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N} :=
  Fin.cons ⟨windowLattice A (Fin n) N, isBounded_windowLattice⟩ fun i ↦
    ⟨x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i,
      x.isBounded_stepLattice i fun j ↦ (min_le_right _ _).trans (hμ j)⟩

@[simp]
private theorem coe_latticeFamily_zero (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (latticeFamily hμ x 0).val = windowLattice A (Fin n) N := by
  rw [latticeFamily, Fin.cons_zero]

@[simp]
private theorem coe_latticeFamily_succ (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : Fin (N + 1)) :
    (latticeFamily hμ x i.succ).val =
      x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i := by
  rw [latticeFamily, Fin.cons_succ]

private theorem rankAtStalk_latticeFamily (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : Fin (N + 2)) (𝔭 : PrimeSpectrum A) :
    Module.rankAtStalk (R := A)
        (RelQuotient (windowLattice A (Fin n) N) (latticeFamily hμ x i).val) 𝔭 =
      familyRank N μ i := by
  cases i using Fin.cases with
  | zero =>
    rw [coe_latticeFamily_zero, (rankAtStalk_relQuotient_eq_zero_iff le_rfl).2 rfl, Pi.zero_apply,
      familyRank_zero]
  | succ i =>
    have hle : x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i ≤
        standard A⟦X⟧ A⸨X⸩ (Fin n) :=
      toSubmodule_le_toSubmodule.1 ((x.toSubmodule_stepLattice _ i).trans_le (x.step_le i))
    rw [coe_latticeFamily_succ, rankAtStalk_relQuotient_eq_add standard_le_windowLattice hle,
      Pi.add_apply, x.rankAtStalk_relQuotient_stepLattice,
      rankAtStalk_relQuotient_windowLattice_standard, Fintype.card_fin, add_comm, familyRank_succ]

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

/-- The lattice of index `i` in a family, for all natural numbers `i`. -/
private theorem coe_latticeFamily_clamp (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) (i : ℕ) :
    (latticeFamily hμ x (Fin.clamp i N).succ).val =
      x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i := by
  refine toSubmodule_injective ?_
  simp only [coe_latticeFamily_succ, x.toSubmodule_stepLattice]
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
    (hrank : ∀ i 𝔭, Module.rankAtStalk (R := A)
      (RelQuotient (windowLattice A (Fin n) N) (Λ i).val) 𝔭 = familyRank N μ i) :
    ∃ x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n)),
      latticeFamily hμ x = Λ := by
  have hwindow (i : Fin (N + 2)) : (Λ i).val ≤ windowLattice A (Fin n) N :=
    (Λ i).property.le_windowLattice
  have h₀ : (Λ 0).val = windowLattice A (Fin n) N :=
    ((rankAtStalk_relQuotient_eq_zero_iff (hwindow 0)).1 (funext fun 𝔭 ↦ by
      rw [hrank, familyRank_zero, Pi.zero_apply])).symm
  let L (i : ℕ) := (Λ (Fin.clamp i N).succ).val
  have hLrank (i : ℕ) (𝔭 : PrimeSpectrum A) : Module.rankAtStalk (R := A)
      (RelQuotient (windowLattice A (Fin n) N) (L i)) 𝔭 = N * n + ∑ j, min i (μ j) := by
    rw [hrank, familyRank_succ]
    simp only [Fin.clamp, min_assoc, min_eq_right (hμ _)]
  have hL (i : ℕ) : L (i + 1) ≤ L i := fun v hv ↦ by
    simpa [transitionExponent, transitionTarget] using hT (.inr (.inl i)) v hv
  have hX (i : ℕ) : ∀ v ∈ L i, (PowerSeries.X : A⟦X⟧) • v ∈ L (i + 1) := fun v hv ↦ by
    simpa [transitionExponent, transitionTarget] using hT (.inr (.inr i)) v hv
  have hle : standard A⟦X⟧ A⸨X⸩ (Fin n) ≤ L 0 := by
    -- `X ^ N` carries `X ^ (-N) A⟦X⟧ⁿ` onto `A⟦X⟧ⁿ`.
    have := (scalar_smul_le_iff N (IsLocalization.Away.algebraMap_isUnit PowerSeries.X)).2
      (h₀ ▸ hT (.inl ()))
    simpa only [L, transitionTarget, Sum.elim_inl, windowLattice_eq_diagonal, diagonal_const,
      zpow_neg, map_inv, smul_inv_smul] using this
  have hstd : L 0 = standard A⟦X⟧ A⸨X⸩ (Fin n) := by
    refine (rankAtStalk_relQuotient_eq_zero_iff hle).1 (funext fun 𝔭 ↦ ?_)
    have := congrFun (rankAtStalk_relQuotient_eq_add (hwindow _) hle) 𝔭
    rw [Pi.add_apply, hLrank, rankAtStalk_relQuotient_windowLattice_standard] at this
    simpa using this
  have hcolength (i : ℕ) (𝔭 : PrimeSpectrum A) : Module.rankAtStalk (R := A)
      (RelQuotient (standard A⟦X⟧ A⸨X⸩ (Fin n)) (L i)) 𝔭 = ∑ j, min i (μ j) := by
    have := congrFun (rankAtStalk_relQuotient_eq_add (standard_le_windowLattice (N := N))
      (hstd ▸ antitone_nat_of_succ_le hL i.zero_le : L i ≤ standard A⟦X⟧ A⸨X⸩ (Fin n))) 𝔭
    rw [Pi.add_apply, hLrank, rankAtStalk_relQuotient_windowLattice_standard, Fintype.card_fin,
      add_comm] at this
    exact (Nat.add_right_cancel this).symm
  refine ⟨DemazureSublattice.ofLattices L hstd hL hX hcolength,
    funext fun i ↦ Subtype.ext ?_⟩
  cases i using Fin.cases with
  | zero => rw [coe_latticeFamily_zero, h₀]
  | succ i =>
    rw [coe_latticeFamily_succ, DemazureSublattice.stepLattice_ofLattices]
    simp only [L]
    rw [Fin.clamp_val_self]

variable [Algebra R A]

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
  ⟨fun i ↦ boundedGrassmannianPoint R (latticeFamily hμ x i) (rankAtStalk_latticeFamily hμ x i),
    fun a ↦ by
      simpa only [toSubmodule_boundedGrassmannianPoint] using
        (map_shift_pow_boundedTensorEquiv_le_iff A _).2 (latticeFamily_transition hμ x a)⟩

private theorem pointFamily_injective (hμ : ∀ j, μ j ≤ N) :
    Function.Injective (pointFamily (A := A) (n := n) R hμ) := by
  intro x y h
  refine DemazureSublattice.ext_stepLattice (PowerSeries.X_mem_nonZeroDivisors A) fun i ↦ ?_
  rw [← coe_latticeFamily_clamp hμ, ← coe_latticeFamily_clamp hμ]
  exact congrArg Subtype.val (boundedGrassmannianPoint_inj.1 (congrFun (congrArg Subtype.val h) _))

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
    rw [Fin.clamp_val_self] at h₀ h₁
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
  rw [pointFamily, toSubmodule_boundedGrassmannianPoint, hx, hΛ]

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
      toSchemeHom (boundedGrassmannianPoint R (latticeFamily hμ x i)
        (rankAtStalk_latticeFamily hμ x i)) := by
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
    latticeFamily hμ (demazureMap f x) i =
      ⟨latticeMap n f (latticeFamily hμ x i).val,
        isBounded_latticeMap n f (latticeFamily hμ x i).property⟩ := by
  refine Subtype.ext ?_
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

private theorem familySchemeEquiv_demazureMap (hμ : ∀ j, μ j ≤ N)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (familySchemeEquiv R hμ (demazureMap f x)).val =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (familySchemeEquiv R hμ x).val := by
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [(familySchemeEquiv R hμ (demazureMap f x)).property, Category.assoc,
      (familySchemeEquiv R hμ x).property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.hom.comp_algebraMap.symm
  · rw [Category.assoc, familySchemeEquiv_comp_π, familySchemeEquiv_comp_π]
    simp only [latticeFamily_demazureMap]
    exact (congrArg toSchemeHom (boundedGrassmannianPoint_latticeMap n f (latticeFamily hμ x i)
      (rankAtStalk_latticeFamily hμ x i))).trans (toSchemeHom_map _ _)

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

/-- The structure morphism of the Demazure resolution is proper. -/
instance isProper_demazureScheme_hom : IsProper (demazureScheme R n μ).hom :=
  Scheme.IsProjectiveOver.isProper R (X := (demazureScheme R n μ).left)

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

/-- The morphism over `Spec R` from the Demazure resolution to the chart of pole order `N` that a
natural transformation to the lattices of pole order at most `N` induces. -/
private noncomputable def toLatticeChart
    (φ : demazureResolution R n μ ⟶ (boundedLatticeSubfunctor R n N).toFunctor) :
    demazureScheme R n μ ⟶ Over.mk (latticeChartToSpec R n N) :=
  (CommAlgCat.algebraPointsFunctor R).preimage <|
    (demazureResolutionIso R n μ).inv ≫ φ ≫ (boundedLatticeSubfunctorIso R n N).hom

private theorem demazureResolutionIso_hom_comp_map_toLatticeChart
    (φ : demazureResolution R n μ ⟶ (boundedLatticeSubfunctor R n N).toFunctor) :
    (demazureResolutionIso R n μ).hom ≫
        (CommAlgCat.algebraPointsFunctor R).map (toLatticeChart φ) =
      φ ≫ (boundedLatticeSubfunctorIso R n N).hom := by
  rw [toLatticeChart, Functor.map_preimage, Iso.hom_inv_id_assoc]

private theorem demazureSchemeEquiv_comp_toLatticeChart
    (φ : demazureResolution R n μ ⟶ (boundedLatticeSubfunctor R n N).toFunctor)
    {A : Type u} [CommRing A] [Algebra R A]
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (demazureSchemeEquiv R A x).val ≫ (toLatticeChart φ).left =
      (latticeChartEquiv R n N A (φ.app (.of R A) x)).val := by
  have h := congrArg Over.Hom.left (ConcreteCategory.congr_hom (NatTrans.congr_app
    (demazureResolutionIso_hom_comp_map_toLatticeChart φ) (.of R A)) x)
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  -- By definition `algebraPointsFunctor` is the restriction of `pointsFunctor` along `opOp`, and
  -- its values are types of morphisms over `Spec R`. Rewriting does not see through this, so the
  -- point `y` of `x` is given its type as a morphism, and `h` is chained as a term.
  let y : (algSpec (.of R)).obj (.op (.of R A)) ⟶ demazureScheme R n μ :=
    (demazureResolutionIso R n μ).hom.app (.of R A) x
  have hy : y.left = (demazureSchemeEquiv R A x).val :=
    demazureResolutionIso_hom_app_left (A := .of R A) x
  have hcomp := congrArg Over.Hom.left (CommAlgCat.pointsFunctor_map_app_apply
    (toLatticeChart φ) (.op (.op (.of R A))) y)
  rw [Over.comp_left, hy] at hcomp
  exact hcomp.symm.trans <| h.trans <| boundedLatticeSubfunctorIso_hom_app_left (A := .of R A) _

-- By definition `demazureSchemeToLatticeChart` and `demazureSchemeStepToLatticeChart` below are
-- values of `toLatticeChart`. The lemmas on them unfold this to quote those on `toLatticeChart`.

variable (R n μ) in
/-- **The map from the Demazure resolution to the lattices, as a morphism of schemes.** The morphism
over `Spec R` from `D_μ` to the chart of lattices of pole order at most the largest part of `μ` that
sends a chain to its last member. -/
noncomputable def demazureSchemeToLatticeChart :
    demazureScheme R n μ ⟶ Over.mk (latticeChartToSpec R n (univ.sup μ)) :=
  toLatticeChart (demazureResolutionToBounded R n μ)

variable (R n μ) in
/-- On functors of points, the morphism to the chart is the map `demazureResolutionToBounded`. -/
@[reassoc]
theorem demazureResolutionIso_hom_comp_map_demazureSchemeToLatticeChart :
    (demazureResolutionIso R n μ).hom ≫
        (CommAlgCat.algebraPointsFunctor R).map (demazureSchemeToLatticeChart R n μ) =
      demazureResolutionToBounded R n μ ≫ (boundedLatticeSubfunctorIso R n (univ.sup μ)).hom :=
  demazureResolutionIso_hom_comp_map_toLatticeChart _

/-- **The morphism to the chart on points.** The point of a chain goes to the point of its last
member. -/
@[reassoc (attr := simp)]
theorem demazureSchemeEquiv_comp_demazureSchemeToLatticeChart {A : Type u} [CommRing A]
    [Algebra R A]
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (demazureSchemeEquiv R A x).val ≫ (demazureSchemeToLatticeChart R n μ).left =
      (latticeChartEquiv R n (univ.sup μ) A
        ⟨x.lattice, x.isBounded_lattice fun j ↦ le_sup (mem_univ j)⟩).val :=
  (demazureSchemeEquiv_comp_toLatticeChart _ x).trans <|
    congrArg (fun Λ ↦ (latticeChartEquiv R n (univ.sup μ) A Λ).val) <|
      Subtype.ext (coe_demazureResolutionToBounded_app_apply (A := .of R A) x)

variable (R n μ) in
/-- **The members of the chain, as morphisms of schemes.** The morphism over `Spec R` from `D_μ` to
the chart of lattices of pole order at most `N` that sends a chain to its `i`-th member, for `N`
such that `min i (μ j) ≤ N` for all `j`. -/
noncomputable def demazureSchemeStepToLatticeChart {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    demazureScheme R n μ ⟶ Over.mk (latticeChartToSpec R n N) :=
  toLatticeChart (demazureResolutionStepToBounded R n μ hN)

/-- The morphisms of the members of the chain are morphisms over `Spec R`. -/
@[reassoc (attr := simp)]
theorem demazureSchemeStepToLatticeChart_left_toSpec {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    (demazureSchemeStepToLatticeChart R n μ hN).left ≫ latticeChartToSpec R n N =
      (demazureScheme R n μ).hom :=
  Over.w (demazureSchemeStepToLatticeChart R n μ hN)

variable (R n μ) in
/-- On functors of points, the morphism of the `i`-th member of the chain is the map
`demazureResolutionStepToBounded`. -/
@[reassoc]
theorem demazureResolutionIso_hom_comp_map_demazureSchemeStepToLatticeChart {i N : ℕ}
    (hN : ∀ j, min i (μ j) ≤ N) :
    (demazureResolutionIso R n μ).hom ≫
        (CommAlgCat.algebraPointsFunctor R).map (demazureSchemeStepToLatticeChart R n μ hN) =
      demazureResolutionStepToBounded R n μ hN ≫ (boundedLatticeSubfunctorIso R n N).hom :=
  demazureResolutionIso_hom_comp_map_toLatticeChart _

/-- **The members of the chain on points.** The morphism of the `i`-th member sends the point of a
chain to the point of its `i`-th member. -/
@[reassoc (attr := simp)]
theorem demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart {i N : ℕ}
    (hN : ∀ j, min i (μ j) ≤ N) {A : Type u} [CommRing A] [Algebra R A]
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    (demazureSchemeEquiv R A x).val ≫ (demazureSchemeStepToLatticeChart R n μ hN).left =
      (latticeChartEquiv R n N A ⟨x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i,
        x.isBounded_stepLattice i hN⟩).val :=
  (demazureSchemeEquiv_comp_toLatticeChart _ x).trans <|
    congrArg (fun Λ ↦ (latticeChartEquiv R n N A Λ).val) <|
      Subtype.ext (coe_demazureResolutionStepToBounded_app_apply (A := .of R A) x hN)

/-- From the largest part of `μ` on, the members of the chain are its last member. -/
theorem demazureSchemeStepToLatticeChart_eq_demazureSchemeToLatticeChart {i : ℕ}
    (hi : ∀ j, μ j ≤ i) :
    demazureSchemeStepToLatticeChart R n μ (i := i) (N := univ.sup μ)
        (fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j))) =
      demazureSchemeToLatticeChart R n μ := by
  refine congrArg toLatticeChart (NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ Subtype.ext ?_))
  rw [coe_demazureResolutionStepToBounded_app_apply, coe_demazureResolutionToBounded_app_apply]
  exact toSubmodule_injective ((x.toSubmodule_stepLattice _ i).trans (x.step_eq_of_forall_le hi))

/-- The morphisms of the `i`-th member for different bounds of the pole order correspond under the
closed immersions of the charts. -/
@[reassoc (attr := simp)]
theorem demazureSchemeStepToLatticeChart_comp_latticeChartDiagram_map {i N M : ℕ}
    (hN : ∀ j, min i (μ j) ≤ N) (h : N ≤ M) :
    demazureSchemeStepToLatticeChart R n μ hN ≫ (latticeChartDiagram R n).map (homOfLE h) =
      demazureSchemeStepToLatticeChart R n μ fun j ↦ (hN j).trans h := by
  refine Over.OverMorphism.ext <|
    Scheme.hom_ext_of_forall_spec_over (demazureScheme R n μ).hom fun A _ _ a ha ↦ ?_
  obtain ⟨x, hx⟩ := (demazureSchemeEquiv R A).surjective ⟨a, ha⟩
  obtain rfl : (demazureSchemeEquiv R A x).val = a := congrArg Subtype.val hx
  rw [Over.comp_left, demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart_assoc,
    demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart]
  exact latticeChartEquiv_comp_latticeChartDiagram_map h _

variable (R n μ) in
/-- The morphism of the `i`-th member of the chain to the chart of pole order the largest part of
`μ`, as a morphism of schemes. -/
noncomputable abbrev demazureSchemeStep (i : ℕ) :
    (demazureScheme R n μ).left ⟶ latticeChart R n (univ.sup μ) :=
  (demazureSchemeStepToLatticeChart R n μ (i := i)
    fun j ↦ (min_le_right _ _).trans (le_sup (mem_univ j))).left

section Chain

variable {U : (demazureScheme R n μ).left.Opens} (hU : IsAffineOpen U)

/-- **The universal chain** over an affine open `U` of the Demazure resolution, with coordinate ring
`A`: the chain of lattices in `A⸨X⸩ⁿ` of the point `Spec A ≅ U ⟶ D_μ`. -/
noncomputable def demazureSchemeChain :
    DemazureSublattice (Ideal.span {(PowerSeries.X : Γ((demazureScheme R n μ).left, U)⟦X⟧)}) μ
      (standard Γ((demazureScheme R n μ).left, U)⟦X⟧ Γ((demazureScheme R n μ).left, U)⸨X⸩
        (Fin n)) :=
  letI := (demazureScheme R n μ).sectionsAlgebra U
  (demazureSchemeEquiv R Γ((demazureScheme R n μ).left, U)).symm
    ⟨hU.fromSpec, (demazureScheme R n μ).hom.fromSpec_toSpec hU⟩

/-- The point of the universal chain over `U` is the inclusion of `U`. -/
@[simp]
theorem demazureSchemeEquiv_demazureSchemeChain :
    letI := (demazureScheme R n μ).sectionsAlgebra U
    (demazureSchemeEquiv R Γ((demazureScheme R n μ).left, U) (demazureSchemeChain hU)).val =
      hU.fromSpec := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- **The members of the universal chain.** The `i`-th lattice of the universal chain over an affine
open `U` is the lattice of the restriction to `U` of the morphism of the `i`-th member. -/
theorem latticeChartEquiv_stepLattice_demazureSchemeChain {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    letI := (demazureScheme R n μ).sectionsAlgebra U
    (latticeChartEquiv R n N Γ((demazureScheme R n μ).left, U)
        ⟨(demazureSchemeChain hU).stepLattice (PowerSeries.X_mem_nonZeroDivisors
            Γ((demazureScheme R n μ).left, U)) i,
          (demazureSchemeChain hU).isBounded_stepLattice i hN⟩).val =
      hU.fromSpec ≫ (demazureSchemeStepToLatticeChart R n μ hN).left := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  rw [← demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart,
    demazureSchemeEquiv_demazureSchemeChain]

/-- **Restriction of the universal chain.** For affine opens `V ≤ U`, the universal chain over `V`
is the base change of the one over `U` along the restriction of functions. -/
@[simp]
theorem demazureMap_demazureSchemeChain {V : (demazureScheme R n μ).left.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ U) :
    letI := (demazureScheme R n μ).sectionsAlgebra U
    letI := (demazureScheme R n μ).sectionsAlgebra V
    demazureMap (CommAlgCat.ofHom ((demazureScheme R n μ).hom.resₐ hVU)) (demazureSchemeChain hU) =
      demazureSchemeChain hV := by
  let := (demazureScheme R n μ).sectionsAlgebra U
  let := (demazureScheme R n μ).sectionsAlgebra V
  refine (demazureSchemeEquiv R Γ((demazureScheme R n μ).left, V)).injective (Subtype.ext ?_)
  refine (demazureSchemeEquiv_demazureMap (CommAlgCat.ofHom ((demazureScheme R n μ).hom.resₐ hVU))
    (demazureSchemeChain hU)).trans ?_
  rw [demazureSchemeEquiv_demazureSchemeChain, demazureSchemeEquiv_demazureSchemeChain,
    CommAlgCat.hom_ofHom, Scheme.Hom.resₐ_toRingHom, CommRingCat.ofHom_hom]
  exact hU.map_fromSpec hV (homOfLE hVU).op

/-- For affine opens `V ≤ U`, the coefficientwise restriction of a vector in the `i`-th member of
the universal chain over `U` lies in the `i`-th member of the universal chain over `V`. -/
theorem mapRingHom_mem_stepLattice_demazureSchemeChain {V : (demazureScheme R n μ).left.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ U) {i : ℕ}
    {v : Fin n → Γ((demazureScheme R n μ).left, U)⸨X⸩}
    (hv : v ∈ (demazureSchemeChain hU).stepLattice
      (PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, U)) i) :
    (fun j ↦ HahnSeries.mapRingHom
        ((demazureScheme R n μ).left.presheaf.map (homOfLE hVU).op).hom (v j)) ∈
      (demazureSchemeChain hV).stepLattice
        (PowerSeries.X_mem_nonZeroDivisors Γ((demazureScheme R n μ).left, V)) i := by
  have hN (j : Fin n) := min_le_left i (μ j)
  exact mapRingHom_mem_of_latticeChartEquiv_eq n hU hV hVU
    (Λ := ⟨_, (demazureSchemeChain hU).isBounded_stepLattice i hN⟩)
    (Λ' := ⟨_, (demazureSchemeChain hV).isBounded_stepLattice i hN⟩)
    (latticeChartEquiv_stepLattice_demazureSchemeChain hU hN)
    (latticeChartEquiv_stepLattice_demazureSchemeChain hV hN) hv

end Chain

/-- **The members of the chain determine a morphism to the Demazure resolution.** If no part of `μ`
exceeds `N`, two morphisms to `D_μ` over `Spec R` agree when their composites with the morphisms of
the members `L 1, …, L N` of the chain agree. -/
theorem demazureScheme_hom_ext (hN : ∀ j, μ j ≤ N) {T : Over (Spec (.of R))}
    {f g : T ⟶ demazureScheme R n μ}
    (h : ∀ i : Fin N,
      f ≫ demazureSchemeStepToLatticeChart R n μ (i := i + 1)
          (fun j ↦ (min_le_right _ _).trans (hN j)) =
        g ≫ demazureSchemeStepToLatticeChart R n μ (i := i + 1)
          (fun j ↦ (min_le_right _ _).trans (hN j))) :
    f = g := by
  refine Over.OverMorphism.ext <| Scheme.hom_ext_of_forall_spec_over T.hom fun A _ _ a ha ↦ ?_
  obtain ⟨x, hx⟩ := (demazureSchemeEquiv R A).surjective ⟨a ≫ f.left, by simp [ha]⟩
  obtain ⟨y, hy⟩ := (demazureSchemeEquiv R A).surjective ⟨a ≫ g.left, by simp [ha]⟩
  replace hx : (demazureSchemeEquiv R A x).val = a ≫ f.left := congrArg Subtype.val hx
  replace hy : (demazureSchemeEquiv R A y).val = a ≫ g.left := congrArg Subtype.val hy
  have hstep (i : Fin N) : x.step (i + 1) = y.step (i + 1) := by
    have hi := congrArg (a ≫ ·.left) (h i)
    simp only [Over.comp_left, ← reassoc_of% hx, ← reassoc_of% hy,
      demazureSchemeEquiv_comp_demazureSchemeStepToLatticeChart] at hi
    have hxy := congrArg (fun Λ ↦ Λ.val.toSubmodule)
      ((latticeChartEquiv R n N A).injective (Subtype.ext hi))
    simpa only [DemazureSublattice.toSubmodule_stepLattice] using hxy
  suffices x = y by rw [← hx, ← hy, this]
  have hlattice (i : ℕ) (hi : i ≤ N) : x.step i = y.step i := by
    obtain _ | i := i
    · rw [x.step_zero, y.step_zero]
    · exact hstep ⟨i, hi⟩
  refine DemazureSublattice.ext fun i ↦ ?_
  obtain hi | hi := le_total i N
  · exact hlattice i hi
  · rw [x.step_eq_of_forall_le fun j ↦ (hN j).trans hi, ← x.step_eq_of_forall_le hN,
      y.step_eq_of_forall_le fun j ↦ (hN j).trans hi, ← y.step_eq_of_forall_le hN,
      hlattice N le_rfl]

variable (R) in
/-- **The Demazure resolution as a scheme of chains.** If no part of `μ` exceeds `N`, the members
`L 1, …, L N` of the chain embed the Demazure resolution as a closed subscheme into the product over
`Spec R` of `N` copies of the chart of lattices of pole order at most `N`. -/
theorem isClosedImmersion_lift_demazureSchemeStepToLatticeChart (hN : ∀ j, μ j ≤ N) :
    IsClosedImmersion (Limits.Pi.lift fun i : Fin N ↦
      demazureSchemeStepToLatticeChart R n μ (i := i + 1) (N := N)
        fun j ↦ (min_le_right _ _).trans (hN j)).left := by
  have : Mono (Limits.Pi.lift fun i : Fin N ↦
      demazureSchemeStepToLatticeChart R n μ (i := i + 1) (N := N)
        fun j ↦ (min_le_right _ _).trans (hN j)) := by
    refine ⟨fun f g hfg ↦ demazureScheme_hom_ext hN fun i ↦ ?_⟩
    simpa using congrArg (· ≫ Limits.Pi.π _ i) hfg
  have : IsSeparated (∏ᶜ fun _ : Fin N ↦ Over.mk (latticeChartToSpec R n N)).hom :=
    -- Instance search does not find this for a class of morphisms such as `@IsSeparated`.
    have := Over.isClosedUnderFiniteProducts @IsSeparated (X := Spec (.of R))
    (MorphismProperty.overObj @IsSeparated).prop_product fun _ ↦
      (inferInstance : IsSeparated (latticeChartToSpec R n N))
  exact Over.Hom.isClosedImmersion_left _

/-- The morphism from the Demazure resolution to the chart of lattices is proper. -/
instance isProper_demazureSchemeToLatticeChart_left :
    IsProper (demazureSchemeToLatticeChart R n μ).left := by
  have : IsProper (Over.mk (latticeChartToSpec R n (univ.sup μ))).hom := by
    simpa using isProper_latticeChartToSpec R n (univ.sup μ)
  exact (demazureSchemeToLatticeChart R n μ).isProper_left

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
