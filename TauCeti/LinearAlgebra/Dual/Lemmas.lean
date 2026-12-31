/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Module.Submodule.FilteredIntersection
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Linear functionals and hyperplanes

A functional `f` with `f x = 1` splits a module into the line through `x` and the kernel of `f`.
This file records the projection `id - f(·) • x` that this splitting defines, the factorization
of `r • id` through `f` when `r` annihilates `ker f`, and the dimension count for the trace of
`ker f` on a subspace on which `f` does not vanish. A basis `X` with `f (X j) ≠ 0` yields a basis
of `ker f` by moving each other `X i` into `ker f` along `X j`.
A codimension-one subspace, even in an infinite-dimensional ambient space, is the kernel
of a nonzero functional. Since functionals separate points, a vector space whose endomorphism
algebra is finite-dimensional is itself finite-dimensional. In a projective module over any
semiring, functionals also detect membership in `I • M` for a two-sided ideal `I`.
Over a field, a linearly independent family of vectors has a biorthogonal family of functionals,
and on a finite-dimensional space a linearly independent family of functionals has a biorthogonal
family of vectors. Finitely many linearly independent functionals take independent values on any
vector space. Over any ring, a finite biorthogonal family of vectors `v` and linear forms `f`
splits the module as the span of the `v j` plus the common kernel of the `f i`. Linearly
independent functionals, as many as the dimension, span the dual space
and so separate points. Conversely, a separating family of functionals on a finite-dimensional
space contains such a family, which gives coordinates on the space.

## Main results

* `Module.Dual.ker_id_sub_smulRight`: if `f x = 1`, the kernel of `id - f(·) • x` is the line
  through `x`.
* `Module.Dual.smulRight_smul_eq_smul_id`: if `f x = 1` and `r` annihilates `ker f`, then
  `r • id` factors through `f` as `y ↦ (r • f) y • x`.
* `Module.Dual.linearIndependent_iff_apply_basis`: a family of forms is linearly independent
  exactly when the family of its coefficient vectors with respect to a basis is.
* `Module.Dual.eval_eq_applyₗ`: evaluation into the double dual is `LinearMap.applyₗ`.
* `Module.Dual.linearIndependent_proj` and `Module.Dual.span_range_proj`: the coordinate
  projections on `ι → R` are linearly independent in the dual space, and span it when `ι` is
  finite.
* `Module.Dual.apply_eq_mul_apply_of_nonneg`: over an ordered ring, if `f x = 1`, a functional `g`
  nonnegative on the half-space `{v | 0 ≤ f v}` is the multiple `g x • f` of `f`.
* `Module.Dual.exists_nonpos_smul_eq_of_max_nonneg`: over a linearly ordered field, if `φ ≠ 0` and
  `0 ≤ max (φ y) (ψ y)` for every `y`, then `ψ = c • φ` for some `c ≤ 0`.
* `Module.Dual.finrank_ker_inf_add_one`: if `f` does not vanish on a finite-dimensional subspace
  `U`, then `ker f ⊓ U` has codimension one in `U`. This is the relative form of Mathlib's
  `Module.Dual.finrank_ker_add_one_of_ne_zero`.
* `Module.Dual.finrank_quotient_ker_eq_one_of_ne_zero`: the kernel of a nonzero functional has
  codimension one.
* `Module.Dual.apply_smul_eq_apply_smul_of_finrank_eq_one`: any two functionals on a line are
  proportional, `c w • ψ = ψ w • c`.
* `Module.Dual.smul_evalEquiv_symm_dualMap`: on a line `L`, the vector whose pairings are
  `ψ ↦ β (C.symm ψ)` for `C : P ≃ L^*` is `β p / C p w` times `w`, in the multiplied-out form
  `C p w • x = β p • w`.
* `Module.Dual.linearIndependent_sub_div_smul` and `Module.Dual.span_sub_div_smul_eq_ker`: if
  `X` is a basis and `f (X j) ≠ 0`, the vectors `X i - (f (X i) / f (X j)) • X j`, `i ≠ j`, form a
  basis of `ker f`.
* `Module.Dual.span_sup_inf_ker_ne_top`: if `ker φ₁ ≠ ker φ₂` both avoid `p`, then
  `span K {p} ⊔ (ker φ₁ ⊓ ker φ₂) ≠ ⊤`.
* `TauCeti.exists_forall_pos_and_forall_notMem`: find a point preserving finitely many strict
  linear inequalities while avoiding finitely many proper submodules.
* `Module.Dual.exists_mem_span_eqOn`: the span of a separating family contains a form agreeing
  with any prescribed functional on a given finite-dimensional subspace.
* `Module.Dual.span_range_comp_eq_top_of_injective`: pulling a spanning family of forms back along
  an injective linear map still spans the dual.
* `Submodule.exists_dual_ker_eq_of_finrank_quotient_eq_one`: every codimension-one subspace
  is the kernel of a nonzero functional.
* `Submodule.exists_dual_apply_eq_one_of_ne_top`: if a subspace `p` is not everything, some
  functional vanishes on `p` and equals one at some vector.
* `Submodule.exists_dual_le_ker_forall_mem_of_apply_eq_zero`: over an infinite field, some
  functional vanishes on a given subspace and at no member of a finite family outside it.
* `Submodule.isCompl_span_range_iInf_ker_of_apply_eq_ite`: a finite biorthogonal family of vectors
  `v` and linear forms `f` splits the module as `span (range v) ⊕ ⋂ᵢ ker (f i)`.
* `Module.forall_dual_apply_mem_iff`: in a projective module, `m ∈ I • M` for a two-sided ideal
  `I` exactly when every linear functional takes a value in `I` at `m`.
* `Module.subsingleton_linearMap_of_subsingleton_dual`: a module with zero dual has only the zero
  linear map into any projective module.
* `Module.Finite.of_finite_end`: a vector space is finite-dimensional once its endomorphism
  algebra is, and `Module.Finite.of_surjective_end`: in particular once a finite-dimensional space
  maps linearly onto its endomorphism algebra.
* `Module.Dual.finite_of_iInf_ker_eq_bot`: over a ring with the strong rank condition, finitely
  many functionals on `R^κ` with no common zero but `0` force `κ` to be finite.
* `LinearMap.finrank_range_flip`: a pairing `B : V₁ →ₗ[K] V₂ →ₗ[K] K` with `V₂` reflexive and
  its transpose `B.flip` have the same rank.
* `LinearIndependent.exists_dual_forall_apply_eq_ite`: a linearly independent family of vectors
  has a biorthogonal family of functionals, `f i (v j) = if i = j then 1 else 0`.
* `LinearIndependent.exists_forall_apply_eq_ite_of_dual`: on a finite-dimensional space, a linearly
  independent family of functionals has a biorthogonal family of vectors.
* `LinearIndependent.pi_surjective`: finitely many linearly independent functionals assemble into
  a surjective map `LinearMap.pi l`, on any vector space.
* `LinearIndependent.eq_zero_of_forall_apply_eq_zero`: linearly independent functionals, as many
  as the dimension, have no common zero but `0`.
* `LinearIndependent.exists_sum_smul_eq_proj`, `LinearIndependent.pi_bijective`,
  `LinearIndependent.det_pi_ne_zero`: `#ι` linearly independent forms on `Kⁱ` express every
  coordinate projection and assemble into a bijective endomorphism of nonzero determinant.
* `Module.Dual.span_range_proj` and `LinearIndependent.exists_linearIndependent_sumElim_proj`: the
  coordinate forms span the dual of `Rⁱ`, so over a field a linearly independent family of forms
  extends by coordinate forms to a basis of the dual.
* `LinearIndependent.exists_linearEquiv_pi_apply_eq`: finitely many linearly independent forms on a
  finite-dimensional space are among the coordinates of a linear isomorphism with `Kⁿ`.
* `Module.Dual.exists_ne_zero_apply_nonpos`: in a module of rank greater than one over a linearly
  ordered division ring, any two linear functionals are both nonpositive at some nonzero vector.
* `Module.Dual.exists_ne_apply_nonneg_of_finrank_le_add_two`: if `W` is finite-dimensional and `U`
  has codimension at most two in `W`, three functionals vanishing on `U` cannot each vanish on its
  own one of three vectors of `W` and be negative on the other two.
* `Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot`: on a finite-dimensional space, a family
  of functionals with no common zero but `0` contains `finrank K V` members that form coordinates.
* `Module.Dual.exists_finset_forall_eq_of_separating_ker`: if a family of functionals separates
  the finite-dimensional kernel of a linear map `P`, then finitely many of them separate all
  vectors together with `P`, over a division ring and with no cardinality assumption on the family.
* `Module.Dual.exists_eq_sum_smul_of_iInf_ker_le_ker`: on a finite-dimensional space, a functional
  vanishing on the common kernel of a family of functionals is a finite combination of its members.
* `Matrix.of_apply_eq_mul_transpose_toMatrix'_pi` and `Matrix.det_of_apply_eq_det_mul_det_pi`:
  evaluating linear forms `l` on `ι → R` against vectors `x` multiplies `Matrix.of x` on the right
  by `(LinearMap.toMatrix' (LinearMap.pi l))ᵀ`, so for `#ι` forms and `#ι` vectors its determinant
  is `(Matrix.of x).det * LinearMap.det (LinearMap.pi l)`.
-/

public section

namespace Module.Dual

open Module

section Semiring

variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

/-- If `f x = 1`, the kernel of `id - f(·) • x` is the line through `x`. -/
@[simp]
theorem ker_id_sub_smulRight (f : Dual K V) {x : V} (hfx : f x = 1) :
    LinearMap.ker (LinearMap.id - LinearMap.smulRight f x) = K ∙ x := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, sub_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun h => ⟨f y, h.symm⟩, by rintro ⟨c, rfl⟩; simp [hfx]⟩

end Semiring

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- If `f x = 1` and `r` annihilates the kernel of `f`, then multiplication by `r` factors through
`f`: `r • y = (r • f) y • x`, since `y - f y • x` lies in the kernel of `f`. -/
theorem smulRight_smul_eq_smul_id (f : Dual R V) {x : V} (hfx : f x = 1) {r : R}
    (hr : ∀ y ∈ LinearMap.ker f, r • y = 0) :
    LinearMap.smulRight (r • f) x = r • LinearMap.id := by
  ext y
  have h := hr (y - f y • x) (by simp [hfx])
  rw [smul_sub, sub_eq_zero] at h
  simp [h, smul_smul]

end CommRing

section CommSemiring

section Basis

variable {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A family of forms is linearly independent exactly when the family of their coefficient
vectors, the values on a basis, is. -/
theorem linearIndependent_iff_apply_basis (b : Basis ι R M) {L : κ → Dual R M} :
    LinearIndependent R L ↔ LinearIndependent R (fun i j ↦ L i (b j)) := by
  let e : Dual R M ≃ₗ[R] (ι → R) := (b.constr R).symm
  have he : (fun i j ↦ L i (b j)) = e ∘ L := by
    ext
    simp [e]
  rw [he]
  exact (e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn).symm

end Basis

section Proj

variable (R ι : Type*) [CommSemiring R]

/-- Evaluation into the double dual is evaluation into the double `R`-valued `Hom`. -/
theorem eval_eq_applyₗ (M : Type*) [AddCommMonoid M] [Module R M] :
    Dual.eval R M = LinearMap.applyₗ :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- The coordinate projections on `ι → R` are linearly independent in the dual space. -/
theorem linearIndependent_proj :
    LinearIndependent R (fun i : ι ↦ (LinearMap.proj i : Dual R (ι → R))) := by
  classical
  refine linearIndependent_iff'ₛ.mpr fun s l₁ l₂ h j hj ↦ ?_
  simpa [hj, Pi.single_apply] using LinearMap.congr_fun h (Pi.single j (1 : R))

end Proj

end CommSemiring

/-- Replacing a coordinate projection by a form that is nonzero on the corresponding standard
basis vector gives a linearly independent family. -/
theorem linearIndependent_update_proj {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    [DecidableEq ι] (l : Dual R (ι → R)) (j : ι) (hl : l (Pi.single j 1) ≠ 0) :
    LinearIndependent R (Function.update LinearMap.proj j l) := by
  have := Fintype.ofFinite ι
  let e := Pi.basisFun R ι
  have hproj : ⇑e.dualBasis = LinearMap.proj := by
    ext i x
    simp [e]
  have hcoeff : e.dualBasis.repr l j ≠ 0 := by
    simpa only [e, Basis.dualBasis_repr, Pi.basisFun_apply] using hl
  rw [← hproj]
  exact e.dualBasis.linearIndependent.update j l
    ⟨1, one_mem _, e.dualBasis.repr l, mem_nonZeroDivisors_iff_ne_zero.mpr hcoeff,
      by rw [one_smul, Basis.linearCombination_repr]⟩

section OrderedCommRing

variable {R V : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [AddCommGroup V]
  [Module R V]

/-- If `f x = 1`, a functional `g` that is nonnegative on the half-space `{v | 0 ≤ f v}` is the
multiple `g x • f` of `f`. -/
theorem apply_eq_mul_apply_of_nonneg (f g : Dual R V) {x : V} (hfx : f x = 1)
    (hg : ∀ v, 0 ≤ f v → 0 ≤ g v) (u : V) : g u = g x * f u := by
  -- `g` vanishes on the kernel of `f`, which contains `u - f u • x`.
  have hker (v : V) (hv : f v = 0) : g v = 0 :=
    le_antisymm (by simpa using hg (-v) (by simp [hv])) (hg v hv.ge)
  have hrest : f (u - f u • x) = 0 := by simp [hfx]
  calc
    g u = g (f u • x + (u - f u • x)) := by rw [add_sub_cancel]
    _ = g x * f u := by rw [map_add, hker _ hrest, map_smul, smul_eq_mul, add_zero, mul_comm]

end OrderedCommRing

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- If a functional `f` does not vanish on a finite-dimensional subspace `U`, then `ker f ⊓ U` has
codimension one in `U`. -/
theorem finrank_ker_inf_add_one {f : Dual K V} {U : Submodule K V} [FiniteDimensional K U]
    (hU : ¬ U ≤ LinearMap.ker f) :
    finrank K ↥(LinearMap.ker f ⊓ U) + 1 = finrank K U := by
  have hne : f.domRestrict U ≠ 0 := fun h => hU fun x hx => by
    simpa using LinearMap.congr_fun h ⟨x, hx⟩
  have hker : LinearMap.ker (f.domRestrict U) = (LinearMap.ker f ⊓ U).comap U.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have hfin := finrank_ker_add_one_of_ne_zero hne
  rwa [hker, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at hfin

/-- A hyperplane contained in the kernel of a nonzero functional equals that kernel. -/
theorem ker_eq_of_le_of_finrank_add_one (f : Dual K V)
    (hf : f ≠ 0) {S : Submodule K V} (hle : S ≤ LinearMap.ker f)
    (hdim : finrank K S + 1 = finrank K V) : LinearMap.ker f = S := by
  -- the hypothesis `hdim` forces `V` to be finite-dimensional
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hker := finrank_ker_add_one_of_ne_zero hf
  omega

/-- The kernel of a nonzero functional has codimension one. The ambient vector space need not be
finite-dimensional. -/
theorem finrank_quotient_ker_eq_one_of_ne_zero {f : Dual K V} (hf : f ≠ 0) :
    finrank K (V ⧸ LinearMap.ker f) = 1 := by
  rw [(f.quotKerEquivOfSurjective (LinearMap.surjective_iff_ne_zero.2 hf)).finrank_eq,
    finrank_self]

/-- Subtracting from each `X i`, `i ≠ j`, a multiple of `X j` preserves linear independence. The
multiples `f (X i) / f (X j)` are those that move `X i` into the kernel of `f`. -/
theorem linearIndependent_sub_div_smul (f : Dual K V) {ι : Type*} {X : ι → V}
    (hX : LinearIndependent K X) (j : ι) :
    LinearIndependent K fun i : {i // i ≠ j} ↦ X i - (f (X i) / f (X j)) • X j := by
  classical
  have h := (linearIndependent_add_smul_iff (v := X)
    (c := Function.update (fun i ↦ -(f (X i) / f (X j))) j 0) (Function.update_self _ _ _)).2 hX
  convert h.comp Subtype.val Subtype.val_injective using 1
  ext i
  simp [Function.update_of_ne i.property, sub_eq_add_neg]

/-- If `X` is a family of `finrank K V` linearly independent vectors and `f (X j) ≠ 0`, the vectors
`X i - (f (X i) / f (X j)) • X j`, `i ≠ j`, span the kernel of `f`. Together with
`Module.Dual.linearIndependent_sub_div_smul`, they form a basis of `ker f`. -/
theorem span_sub_div_smul_eq_ker (f : Dual K V) {ι : Type*} [Fintype ι]
    {X : ι → V} (hX : LinearIndependent K X) (hcard : Fintype.card ι = finrank K V) {j : ι}
    (hj : f (X j) ≠ 0) :
    Submodule.span K (Set.range fun i : {i // i ≠ j} ↦ X i - (f (X i) / f (X j)) • X j) =
      LinearMap.ker f := by
  classical
  -- the index `j` makes `ι` nonempty, so `hcard` forces `V` to be finite-dimensional
  have : FiniteDimensional K V :=
    Module.finite_of_finrank_pos (hcard ▸ Fintype.card_pos_iff.2 ⟨j⟩)
  have hli := f.linearIndependent_sub_div_smul hX j
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [hj]
  · have hker := finrank_ker_add_one_of_ne_zero fun h : f = 0 ↦ hj (by simp [h])
    rw [finrank_span_eq_card hli, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    exact Nat.sub_eq_of_eq_add hker.symm

/-- **A finite separating subfamily.** If a linear map `P` has finite-dimensional kernel and a
family `L` of functionals separates that kernel, then finitely many members of `L` already
separate all of `V` together with `P`: there is a finite `s` such that two vectors with the same
image under `P` and the same values under every `L i`, `i ∈ s`, are equal. The ambient space need
not be finite-dimensional, the target of `P` is only an additive monoid, and no cardinality
assumption is made on the index type. -/
theorem exists_finset_forall_eq_of_separating_ker {ι U : Type*} [AddCommMonoid U] [Module K U]
    (P : V →ₗ[K] U) [FiniteDimensional K (LinearMap.ker P)] (L : ι → Dual K V)
    (hsep : ∀ x : V, P x = 0 → (∀ i, L i x = 0) → x = 0) :
    ∃ s : Finset ι, ∀ F G : V, P F = P G → (∀ i ∈ s, L i F = L i G) → F = G := by
  classical
  let S (s : Finset ι) : Submodule K V := ⨅ i ∈ s, LinearMap.ker (L i)
  have hS : Antitone S := fun _ _ hst ↦ biInf_mono fun _ hi ↦ hst hi
  have hbot : LinearMap.ker P ⊓ ⨅ s, S s = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr ?_
    simp only [S, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact hsep x hx.1 fun i ↦ hx.2 {i} i (Finset.mem_singleton_self i)
  obtain ⟨s, hs⟩ := Submodule.exists_forall_inf_eq_inf_iInf_of_antitone (LinearMap.ker P) S hS
  refine ⟨s, fun F G hP hL ↦ sub_eq_zero.mp ((Submodule.mem_bot K).mp ?_)⟩
  rw [← hbot, ← hs s le_rfl]
  refine Submodule.mem_inf.mpr ⟨(LinearMap.sub_mem_ker_iff_eq P).mpr hP, ?_⟩
  simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, map_sub]
  exact fun i hi ↦ sub_eq_zero.mpr (hL i hi)

end DivisionRing

section Field

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of a family of forms restricted to a finite-dimensional subspace is the
codimension, in that subspace, of their common kernel. -/
theorem finrank_span_restrict_add_finrank_inf_iInf_ker (L : ι → Dual K V)
    (U : Submodule K V) [FiniteDimensional K U] (s : Set ι) :
    finrank K (Submodule.span K ((fun i ↦ (L i).comp U.subtype) '' s)) +
      finrank K ↥(U ⊓ ⨅ i ∈ s, LinearMap.ker (L i)) = finrank K U := by
  let A := Submodule.span K ((fun i ↦ (L i).comp U.subtype) '' s)
  have hA : A.dualCoannihilator =
      (U ⊓ ⨅ i ∈ s, LinearMap.ker (L i)).comap U.subtype := by
    dsimp only [A]
    rw [SetLike.ext'_iff, Submodule.coe_dualCoannihilator_span]
    ext x
    simp
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq A
  rw [hA, (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : U ⊓ ⨅ i ∈ s, LinearMap.ker (L i) ≤ U)).finrank_eq] at h
  exact h

/-- Any two functionals on a line are proportional: `c w • ψ = ψ w • c` for every vector `w`. -/
theorem apply_smul_eq_apply_smul_of_finrank_eq_one (hV : finrank K V = 1) (c ψ : Dual K V)
    (w : V) : c w • ψ = ψ w • c := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp hV
  ext z
  obtain ⟨s, rfl⟩ := he w
  obtain ⟨t, rfl⟩ := he z
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

/-- In a line `L`, let `x` be the vector with pairings `ψ x = β (C.symm ψ)`, for an isomorphism
`C : P ≃ L^*` and a functional `β` on `P`. Then `C p w • x = β p • w` for all `p` and `w`. -/
theorem smul_evalEquiv_symm_dualMap {L P : Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [AddCommGroup P] [Module K P] (hL : finrank K L = 1)
    (C : P ≃ₗ[K] Dual K L) (β : Dual K P) (p : P) (w : L) :
    C p w • (evalEquiv K L).symm (C.symm.dualMap β) = β p • w := by
  rw [← sub_eq_zero]
  refine (forall_dual_apply_eq_zero_iff K _).mp fun ψ ↦ ?_
  -- Applying `β ∘ C.symm` to the proportionality `C p w • ψ = ψ w • C p` of functionals on `L`.
  have h := congrArg (fun q ↦ β (C.symm q))
    ((C p).apply_smul_eq_apply_smul_of_finrank_eq_one hL ψ w)
  simp only [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul] at h
  simp only [map_sub, map_smul, apply_evalEquiv_symm_apply, LinearEquiv.dualMap_apply, smul_eq_mul,
    h, mul_comm, sub_self]

/-- If two hyperplanes `ker φ₁ ≠ ker φ₂` both avoid `p`, then
`span K {p} ⊔ (ker φ₁ ⊓ ker φ₂) ≠ ⊤`. -/
theorem span_sup_inf_ker_ne_top {φ₁ φ₂ : Dual K V} {p : V}
    (hne : LinearMap.ker φ₁ ≠ LinearMap.ker φ₂)
    (hp₁ : p ∉ LinearMap.ker φ₁) (hp₂ : p ∉ LinearMap.ker φ₂) :
    Submodule.span K {p} ⊔ (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) ≠ ⊤ := by
  let ψ : Dual K V := (φ₂ p) • φ₁ - (φ₁ p) • φ₂
  have hle : Submodule.span K {p} ⊔ (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) ≤ LinearMap.ker ψ :=
    sup_le (by rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; simp [ψ, mul_comm])
      fun _ ⟨hv₁, hv₂⟩ => by simp [ψ, LinearMap.mem_ker.mp hv₁, LinearMap.mem_ker.mp hv₂]
  have hψ0 : ψ ≠ 0 := fun h0 => hne <| Submodule.ext fun v => by
    have hv := LinearMap.congr_fun h0 v
    simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      sub_eq_zero] at hv
    have h1 : φ₁ p ≠ 0 := by simpa [LinearMap.mem_ker] using hp₁
    have h2 : φ₂ p ≠ 0 := by simpa [LinearMap.mem_ker] using hp₂
    simp only [LinearMap.mem_ker]
    exact ⟨fun h => (mul_eq_zero.mp (by rw [← hv, h, mul_zero])).resolve_left h1,
      fun h => (mul_eq_zero.mp (by rw [hv, h, mul_zero])).resolve_left h2⟩
  intro htop
  rw [htop, top_le_iff] at hle
  exact hψ0 (LinearMap.ker_eq_top.mp hle)

/-- If a set of functionals separates points, linear combinations of them realize
any prescribed functional on a finite-dimensional subspace. -/
theorem exists_mem_span_eqOn (f : Dual K V) {S : Set (Dual K V)}
    (hS : ∀ v ≠ 0, ∃ f ∈ S, f v ≠ 0)
    (P : Submodule K V) [FiniteDimensional K P] :
    ∃ g ∈ Submodule.span K S, Set.EqOn g f P := by
  have htop : Submodule.span K (P.dualRestrict '' S) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    obtain ⟨g, hg, hgv⟩ := hS v (fun h ↦ hv (Subtype.ext h))
    exact ⟨_, ⟨g, hg, rfl⟩, hgv⟩
  rw [← Submodule.map_span] at htop
  have hf : P.dualRestrict f ∈ (Submodule.span K S).map P.dualRestrict := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨g, hg, he⟩ := Submodule.mem_map.mp hf
  exact ⟨g, hg, fun {v} hv ↦ LinearMap.congr_fun he ⟨v, hv⟩⟩

/-- Pulling a spanning family of forms back along an injective linear map still spans the dual. -/
theorem span_range_comp_eq_top_of_injective {W : Type*} [AddCommGroup W] [Module K W]
    {L : ι → Dual K V} (hL : Submodule.span K (Set.range L) = ⊤) {f : W →ₗ[K] V}
    (hf : Function.Injective f) :
    Submodule.span K (Set.range fun i ↦ (L i).comp f) = ⊤ := by
  simp_rw [← LinearMap.dualMap_apply', Set.range_comp', ← Submodule.map_span, hL,
    Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.dualMap_surjective_of_injective hf

/-- A linear form vanishing on the kernel of another linear form is a multiple of it. This is the
case of a single form in `mem_span_of_iInf_ker_le_ker`. -/
theorem mem_span_singleton_of_ker_le_ker {f g : Dual K V}
    (h : LinearMap.ker f ≤ LinearMap.ker g) : g ∈ K ∙ f := by
  simpa using mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ f) (by simpa using h)

/-- If `ker f ≤ ker g`, then `g` is a multiple of `f`, so `f r * g v = g r * f v` for all vectors
`r` and `v`. -/
theorem mul_apply_eq_mul_apply_of_ker_le_ker {f g : Dual K V}
    (h : LinearMap.ker f ≤ LinearMap.ker g) (r v : V) : f r * g v = g r * f v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_singleton_of_ker_le_ker h)
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Two forms with nested kernels that are both positive on one vector have the same
positive half-space. -/
theorem pos_iff_of_ker_le_ker [LinearOrder K] [IsStrictOrderedRing K]
    {f g : Dual K V} {r : V} (v : V) (hf : 0 < f r) (hg : 0 < g r)
    (h : f.ker ≤ g.ker) : 0 < f v ↔ 0 < g v := by
  rw [← mul_pos_iff_of_pos_left hg,
    ← mul_apply_eq_mul_apply_of_ker_le_ker h r v, mul_pos_iff_of_pos_left hf]

end Field

/-- Over a linearly ordered field, if `φ ≠ 0` and `0 ≤ max (φ y) (ψ y)` for every vector `y`,
then `ψ = c • φ` for some scalar `c ≤ 0`. -/
theorem exists_nonpos_smul_eq_of_max_nonneg {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {φ ψ : Dual K V}
    (hφ : φ ≠ 0) (h : ∀ y, 0 ≤ max (φ y) (ψ y)) : ∃ c ≤ (0 : K), ψ = c • φ := by
  obtain ⟨u, hu⟩ : ∃ u : V, φ u ≠ 0 := by
    by_contra! h0
    exact hφ (LinearMap.ext h0)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, φ u₀ < 0 :=
    (lt_or_gt_of_ne hu).elim (⟨u, ·⟩) fun hpos ↦ ⟨-u, by simpa using hpos⟩
  -- Every vector in `ker φ` lies in `ker ψ`, otherwise `u₀ + t • y` makes both functionals
  -- negative.
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro y huy
    rw [LinearMap.mem_ker] at huy ⊢
    by_contra hvy
    let t : K := -(ψ u₀ + 1) / ψ y
    have h1 : φ (u₀ + t • y) < 0 := by simp [huy, hu₀]
    have h2 : ψ (u₀ + t • y) < 0 := by
      simp only [map_add, map_smul, smul_eq_mul, t, div_mul_cancel₀ _ hvy]
      have : ψ u₀ + -(ψ u₀ + 1) = -1 := by ring
      rw [this]
      exact neg_lt_zero.mpr zero_lt_one
    exact not_lt_of_ge (h (u₀ + t • y)) (max_lt h1 h2)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_span_singleton_of_ker_le_ker hker)
  refine ⟨c, ?_, hc.symm⟩
  have hψu₀ : 0 ≤ c * φ u₀ := by
    have h0 := (le_max_iff.mp (h u₀)).resolve_left (not_le.mpr hu₀)
    simpa [← hc] using h0
  exact nonpos_of_mul_nonneg_left hψu₀ hu₀

/-- The coordinate forms span the dual of `R^ι`. -/
theorem span_range_proj {R ι : Type*} [CommSemiring R] [Finite ι] :
    Submodule.span R (Set.range fun j : ι ↦ (LinearMap.proj j : Dual R (ι → R))) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  have h : (fun j : ι ↦ (LinearMap.proj j : Dual R (ι → R))) = (Pi.basisFun R ι).dualBasis := by
    ext j x
    simp
  rw [h, Basis.span_eq]

end Module.Dual

namespace TauCeti

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Perturb a point `q` along a direction avoiding a finite family of proper submodules so that
finitely many strictly positive linear conditions are preserved while avoiding every submodule in
the family. -/
theorem exists_forall_pos_and_forall_notMem (q : V) (L : Finset (Module.Dual K V))
    (hL : ∀ φ ∈ L, 0 < φ q) (ℬ : Finset (Submodule K V)) (hℬ : ∀ S ∈ ℬ, S ≠ ⊤) :
    ∃ q' : V, (∀ φ ∈ L, 0 < φ q') ∧ (∀ S ∈ ℬ, q' ∉ S) := by
  classical
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun S : ℬ => (S : Submodule K V)) (fun S => hℬ S.val S.property)
  let bounds : Finset K := insert 1 (L.image fun φ => φ q / (|φ v| + 1))
  let ε : K := bounds.min' (Finset.insert_nonempty _ _)
  have hε : 0 < ε := by
    have hmem : ε ∈ bounds := Finset.min'_mem bounds (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [h1]; exact zero_lt_one
    · obtain ⟨φ, hφ, hφeq⟩ := Finset.mem_image.mp h2
      rw [← hφeq]
      exact div_pos (hL φ hφ) (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
  have hbad_fin : (⋃ S ∈ ℬ, {s : K | q + s • v ∈ S}).Finite :=
    ℬ.finite_toSet.biUnion fun S hS => Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ => by
      by_contra hne
      have hdiff : (s₁ - s₂) • v ∈ S := by
        have heq : (q + s₁ • v) - (q + s₂ • v) = (s₁ - s₂) • v := by module
        exact heq ▸ S.sub_mem hs₁ hs₂
      have hvS := S.smul_mem (s₁ - s₂)⁻¹ hdiff
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hvS
      exact hv ⟨S, hS⟩ hvS
  obtain ⟨s, hsIoo, hsnot⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hbad_fin
  refine ⟨q + s • v, fun φ hφ => ?_, fun S hS hmem => hsnot (Set.mem_biUnion hS hmem)⟩
  have hden : 0 < |φ v| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hs_lt : s < φ q / (|φ v| + 1) := lt_of_lt_of_le hsIoo.2
    (Finset.min'_le bounds _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hφ)))
  have hmul : s * (|φ v| + 1) < φ q := (lt_div_iff₀ hden).mp hs_lt
  have hnonneg : 0 ≤ s * (|φ v| + φ v) :=
    mul_nonneg hsIoo.1.le (neg_le_iff_add_nonneg.mp (neg_le_abs (φ v)))
  rw [map_add, map_smul, smul_eq_mul]
  calc
    0 < s := hsIoo.1
    _ ≤ s + s * (|φ v| + φ v) := le_add_of_nonneg_right hnonneg
    _ = s * (|φ v| + 1) + s * φ v := by ring
    _ < φ q + s * φ v := add_lt_add_left hmul _

end OrderedField

end TauCeti

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A subspace of codimension one is the kernel of a nonzero linear functional.
The ambient vector space need not be finite-dimensional. -/
theorem exists_dual_ker_eq_of_finrank_quotient_eq_one (W : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1) :
    ∃ ℓ : Module.Dual K V, ℓ ≠ 0 ∧ LinearMap.ker ℓ = W := by
  have : FiniteDimensional K (V ⧸ W) := Module.finite_of_finrank_pos (by omega)
  let e := LinearEquiv.ofFinrankEq (R := K) (V ⧸ W) K (by simpa using hW)
  refine ⟨e.toLinearMap.comp W.mkQ, ?_, ?_⟩
  · intro h
    have he : Function.Surjective (e.toLinearMap.comp W.mkQ) :=
      e.surjective.comp W.mkQ_surjective
    obtain ⟨v, hv⟩ := he 1
    simp [h] at hv
  · ext v
    simp

/-- If a subspace `p` is not the whole space, some linear functional vanishes on `p` and takes the
value `1` at some vector. -/
theorem exists_dual_apply_eq_one_of_ne_top {p : Submodule K V} (hp : p ≠ ⊤) :
    ∃ (f : Module.Dual K V) (z : V), f z = 1 ∧ p ≤ LinearMap.ker f := by
  obtain ⟨z, hz⟩ := SetLike.exists_notMem_of_ne_top p hp rfl
  obtain ⟨f, hfz, hfp⟩ := exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨f, (f z)⁻¹ • z, by simp [hfz], fun x hx ↦ ?_⟩
  have hxmap : f x ∈ p.map f := ⟨x, hx, rfl⟩
  rw [hfp, mem_bot] at hxmap
  exact hxmap

/-- Over an infinite field, some covector vanishes on a given subspace `S` and at no member of a
finite family of vectors which lies outside `S`. For `S = ⊥` this is Mathlib's
`Module.exists_dual_forall_apply_ne_zero`. -/
theorem exists_dual_le_ker_forall_mem_of_apply_eq_zero {ι K M : Type*} [Finite ι]
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] (S : Submodule K M) (v : ι → M) :
    ∃ f : Module.Dual K M, S ≤ LinearMap.ker f ∧ ∀ i, f (v i) = 0 → v i ∈ S := by
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun i : {i // v i ∉ S} ↦ S.mkQ (v i)) fun i ↦ by simpa using i.property
  refine ⟨g ∘ₗ S.mkQ, ?_, fun i hi ↦ by_contra fun h ↦ hg ⟨i, h⟩ hi⟩
  exact S.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp S.mkQ g)

/-- **Splitting by a biorthogonal family.** If the linear forms `f i` and the vectors `v j` are
biorthogonal, `f i (v j) = if i = j then 1 else 0`, with `ι` finite, then `M` is the internal
direct sum of the span of the `v j` and the common kernel of the `f i`. The projection onto the
first summand is `m ↦ ∑ j, f j m • v j`. -/
theorem isCompl_span_range_iInf_ker_of_apply_eq_ite {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite ι] [DecidableEq ι] {v : ι → M} {f : ι → M →ₗ[R] R}
    (h : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    IsCompl (span R (Set.range v)) (⨅ i, LinearMap.ker (f i)) := by
  have := Fintype.ofFinite ι
  have hcomp : LinearMap.pi f ∘ₗ Fintype.linearCombination R v = LinearMap.id := by
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (funext fun i ↦ ?_)
    simp [Fintype.linearCombination_apply_single, h, Pi.single_apply]
  have hc := (LinearMap.bijective_comp_iff.1 (by rw [hcomp]; exact Function.bijective_id)).2.1
  rwa [Fintype.range_linearCombination, LinearMap.ker_pi] at hc

end Submodule

namespace Module

/-- In a projective module, the elements of `I • M` for a two-sided ideal `I` are those at which
every linear functional takes a value in `I`. For `I = ⊥` this is
`Module.forall_dual_apply_eq_zero_iff`. -/
theorem forall_dual_apply_mem_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] (I : Ideal R) [I.IsTwoSided] (m : M) :
    (∀ φ : Module.Dual R M, φ m ∈ I) ↔ m ∈ I • (⊤ : Submodule R M) := by
  refine ⟨fun h ↦ ?_, fun hm φ ↦ ?_⟩
  · -- Write `m` in a dual basis, `m = ∑ φₓ(m) • x`, with each coefficient in `I`.
    obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := M)
    rw [← hs m, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem_smul (h (FunLike.evalLinearMap R (M →₀ R) x ∘ₗ s)) Submodule.mem_top
  · exact φ.apply_mem_of_mem_smul_top hm

/-- A module with zero dual has only the zero linear map into any projective module. -/
theorem subsingleton_linearMap_of_subsingleton_dual {R T I : Type*} [Semiring R]
    [AddCommMonoid T] [Module R T] [AddCommMonoid I] [Module R I] [Module.Projective R I]
    (hT : Subsingleton (Module.Dual R T)) : Subsingleton (T →ₗ[R] I) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun x ↦ ?_
  refine (forall_dual_apply_eq_zero_iff R (f x)).mp fun φ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun (hT.elim (φ ∘ₗ f) 0) x

end Module

namespace Module.Finite

/-- A vector space whose endomorphism algebra is finite-dimensional is finite-dimensional: for
`x ≠ 0`, evaluation at `x` maps `End_K S` onto `S`. -/
theorem of_finite_end (K S : Type*) [Field K] [AddCommGroup S] [Module K S]
    [Module.Finite K (Module.End K S)] : Module.Finite K S := by
  rcases subsingleton_or_nontrivial S with _ | _
  · infer_instance
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual K S, φ x ≠ 0 := by
    by_contra! h
    exact hx ((forall_dual_apply_eq_zero_iff K x).1 h)
  exact Module.Finite.of_surjective (LinearMap.applyₗ x)
    fun y ↦ ⟨(φ x)⁻¹ • φ.smulRight y, by simp [hφ]⟩

/-- A vector space is finite-dimensional if a finite-dimensional space maps linearly onto its
endomorphism algebra; for instance, a module over a finite-dimensional algebra `A` on which
`Algebra.lsmul : A → End_K S` is surjective. -/
theorem of_surjective_end {K E S F : Type*} [Field K] [AddCommMonoid E] [Module K E]
    [Module.Finite K E] [AddCommGroup S] [Module K S] [FunLike F E (Module.End K S)]
    [LinearMapClass F K E (Module.End K S)] (f : F) (hf : Function.Surjective f) :
    Module.Finite K S :=
  have : Module.Finite K (Module.End K S) := .of_surjective (f : E →ₗ[K] Module.End K S) hf
  .of_finite_end K S

end Module.Finite

/-- Over a ring with the strong rank condition, finitely many functionals on `R^κ` with no common
zero but `0` force `κ` to be finite: they embed `R^κ` into `R^ι`. -/
theorem Module.Dual.finite_of_iInf_ker_eq_bot {R ι κ : Type*} [Ring R] [StrongRankCondition R]
    [Finite ι] (L : ι → Dual R (κ → R)) (h : ⨅ i, LinearMap.ker (L i) = ⊥) : Finite κ := by
  classical
  exact ((Pi.linearIndependent_single_one κ R).map' (LinearMap.pi L)
    (by rw [LinearMap.ker_pi, h])).finite

namespace LinearMap

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [Module.IsReflexive K V₂]

/-- **A pairing and its transpose have the same rank**: for `B : V₁ →ₗ[K] V₂ →ₗ[K] K` with `V₂`
reflexive, the transposed pairing `B.flip : V₂ →ₗ[K] Module.Dual K V₁` is `B.dualMap` composed
with the evaluation isomorphism of `V₂`, so its rank is that of `B`
(`LinearMap.finrank_range_dualMap_eq_finrank_range`). -/
theorem finrank_range_flip (B : V₁ →ₗ[K] V₂ →ₗ[K] K) :
    Module.finrank K (range B.flip) = Module.finrank K (range B) := by
  -- `B.flip` is definitionally `B.dualMap ∘ₗ evalEquiv`, as in Mathlib's
  -- `LinearMap.dualAnnihilator_ker_eq_range_flip`
  change Module.finrank K (range (B.dualMap ∘ₗ (Module.evalEquiv K V₂).toLinearMap)) = _
  rw [range_comp_of_range_eq_top _ (LinearEquiv.range _), finrank_range_dualMap_eq_finrank_range]

end LinearMap

namespace LinearIndependent

open Module

section Biorthogonal

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

/-- A linearly independent family of vectors has a **biorthogonal family of functionals**:
`f i (v j)` is `1` for `i = j` and `0` otherwise. The functional `f i` extends the `i`-th
coordinate on the span of the family. -/
theorem exists_dual_forall_apply_eq_ite {v : ι → V} (hv : LinearIndependent K v) :
    ∃ f : ι → Dual K V, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  choose f hf using fun i ↦
    hv.exists_linearMap_forall_apply_eq (fun j ↦ if i = j then (1 : K) else 0)
  exact ⟨f, hf⟩

/-- On a finite-dimensional space, a linearly independent family of functionals has a
**biorthogonal family of vectors**: `f i (v j)` is `1` for `i = j` and `0` otherwise. -/
theorem exists_forall_apply_eq_ite_of_dual [FiniteDimensional K V] {f : ι → Dual K V}
    (hf : LinearIndependent K f) :
    ∃ v : ι → V, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := hf.exists_dual_forall_apply_eq_ite
  refine ⟨fun j ↦ (evalEquiv K V).symm (g j), fun i j ↦ ?_⟩
  rw [apply_evalEquiv_symm_apply, hg]
  exact if_congr eq_comm rfl rfl

end Biorthogonal

/-- Finitely many linearly independent functionals assemble into a surjective map
`LinearMap.pi l : V →ₗ[K] ι → K`: their values can be prescribed independently. No
finite-dimensionality of `V` is needed. -/
theorem pi_surjective {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    {l : ι → Module.Dual K V} (hl : LinearIndependent K l) :
    Function.Surjective (LinearMap.pi l) := by
  have hl' : LinearIndependent K fun i ↦ (l i : V → K) :=
    hl.map' (LinearMap.ltoFun K V K K) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  -- The values of the family at a vector are the components of `LinearMap.pi l`.
  have hpi : ⇑(LinearMap.pi l) = flip fun i ↦ ⇑(l i) :=
    funext fun v ↦ funext fun i ↦ LinearMap.pi_apply l v i
  rw [← LinearMap.range_eq_top, ← Submodule.span_eq (LinearMap.range (LinearMap.pi l)),
    LinearMap.coe_range, hpi]
  exact span_flip_eq_top_iff_linearIndependent.mpr hl'

section Separation

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι]

/-- Linearly independent linear forms, as many as the dimension, have no common zero but `0`. -/
theorem eq_zero_of_forall_apply_eq_zero {L : ι → Module.Dual K V} (hL : LinearIndependent K L)
    (hcard : Fintype.card ι = Module.finrank K V) {z : V} (hz : ∀ i, L i z = 0) : z = 0 := by
  have hspan := hL.span_eq_top_of_card_eq_finrank' <| by rwa [Subspace.dual_finrank_eq]
  have hz' : z ∈ (Submodule.span K (Set.range L)).dualCoannihilator := by
    rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
    rintro _ ⟨i, rfl⟩
    exact hz i
  rw [hspan] at hz'
  simpa using hz'

end Separation

/-- `#ι` linearly independent forms on `Kⁱ` span its dual, so every coordinate projection is a
combination of them. -/
theorem exists_sum_smul_eq_proj {K ι : Type*} [Field K] [Fintype ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ a : ι → ι → K, ∀ j, ∑ i, a j i • l i = LinearMap.proj j := by
  have hspan : Submodule.span K (Set.range l) = ⊤ :=
    hl.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])
  choose a ha using fun j : ι ↦ (Submodule.mem_span_range_iff_exists_fun K).mp
    (hspan ▸ Submodule.mem_top : LinearMap.proj (φ := fun _ : ι ↦ K) j ∈ _)
  exact ⟨a, ha⟩

open Finset in
/-- A linearly independent family `f` of forms on `Kⁱ` extends by coordinate forms to a basis of
the dual: for some finset `u` of coordinates, `Sum.elim f (proj ∘ (↑) : u → _)` is linearly
independent and has `card ι` members. -/
theorem exists_linearIndependent_sumElim_proj {K ι τ : Type*} [Field K] [Fintype ι] [Fintype τ]
    {f : τ → Module.Dual K (ι → K)} (hf : LinearIndependent K f) :
    ∃ u : Finset ι, LinearIndependent K
        (Sum.elim f fun j : u ↦ (LinearMap.proj (j : ι) : Module.Dual K (ι → K))) ∧
      Fintype.card τ + #u = Fintype.card ι := by
  classical
  obtain ⟨u, hli, hspan⟩ := hf.exists_linearIndependent_sumElim Module.Dual.span_range_proj
  refine ⟨u.toFinset, ?_, ?_⟩
  · convert hli.comp (Sum.map id (Equiv.subtypeEquivRight fun j ↦ Set.mem_toFinset))
      (Sum.map_injective.mpr ⟨Function.injective_id, Equiv.injective _⟩) using 1
    ext (k | j) <;> rfl
  · have hcard := Module.finrank_eq_card_basis (Basis.mk hli hspan.ge)
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hcard
    rw [hcard, Set.toFinset_card]

/-- **Linearly independent forms are coordinates.** Finitely many linearly independent linear
forms `l` on a space `V` of finite dimension `n` are among the coordinates of a linear isomorphism
`A : V ≃ₗ[K] Fin n → K`: their indices are placed injectively by some `σ`, with `A v (σ i) = l i v`.
-/
theorem exists_linearEquiv_pi_apply_eq {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite ι] {l : ι → Module.Dual K V} (hl : LinearIndependent K l)
    {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ (σ : ι → Fin n) (A : V ≃ₗ[K] (Fin n → K)), Function.Injective σ ∧
      ∀ i v, A v (σ i) = l i v := by
  classical
  have := Fintype.ofFinite ι
  -- Complete `l` to a basis of the dual by members of a basis of the dual.
  let b := (Module.finBasis K V).dualBasis
  obtain ⟨u, hli, hspan⟩ := hl.exists_linearIndependent_sumElim b.span_eq
  have hcard : Fintype.card (ι ⊕ u) = n :=
    (Module.finrank_eq_card_basis (Basis.mk hli hspan.ge)).symm.trans
      (Subspace.dual_finrank_eq.trans hn)
  let e : ι ⊕ u ≃ Fin n := Fintype.equivFinOfCardEq hcard
  -- The members of the completed family, as many as the dimension, are coordinates.
  let L : V →ₗ[K] (Fin n → K) := LinearMap.pi ((Sum.elim l fun j : u ↦ b j) ∘ e.symm)
  have hinj : Function.Injective L :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦
      (hli.comp _ e.symm.injective).eq_zero_of_forall_apply_eq_zero (by simp [hn])
        fun j ↦ congrFun hv j
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).mp hinj
  refine ⟨fun i ↦ e (Sum.inl i), LinearEquiv.ofBijective L ⟨hinj, hsurj⟩,
    e.injective.comp Sum.inl_injective, fun i v ↦ ?_⟩
  exact (congrFun (LinearEquiv.ofBijective_apply L (hf := ⟨hinj, hsurj⟩) v) _).trans (by simp [L])

/-- `#ι` linearly independent forms on `Kⁱ` assemble into a bijective endomorphism
`LinearMap.pi l`. -/
theorem pi_bijective {K ι : Type*} [Field K] [Finite ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    Function.Bijective (LinearMap.pi l) := by
  have := Fintype.ofFinite ι
  have hinj : Function.Injective (LinearMap.pi l) :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
      hl.eq_zero_of_forall_apply_eq_zero (by simp) fun i ↦ congr_fun hx i
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `#ι` linearly independent forms on `Kⁱ` have nonzero determinant
`LinearMap.det (LinearMap.pi l)`. -/
theorem det_pi_ne_zero {K ι : Type*} [Field K] [Finite ι]
    {l : ι → Module.Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 :=
  (LinearMap.isUnit_iff_isUnit_det (LinearMap.pi l) |>.mp
    (Module.End.isUnit_iff (LinearMap.pi l) |>.mpr hl.pi_bijective)).ne_zero

end LinearIndependent

namespace Module.Dual

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Coordinates from separating functionals.** On a finite-dimensional space, a family of
functionals with no common zero but `0` contains `finrank K V` members that assemble into a
linear isomorphism `V ≃ K^(finrank K V)`. -/
theorem exists_bijective_pi_of_iInf_ker_eq_bot [FiniteDimensional K V] (L : ι → Dual K V)
    (h : ⨅ i, LinearMap.ker (L i) = ⊥) :
    ∃ c : Fin (finrank K V) → ι, Function.Bijective (LinearMap.pi (L ∘ c)) := by
  have hspan : Submodule.span K (Set.range L) = ⊤ := Submodule.eq_top_iff'.mpr fun f ↦
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (by simp [h])
  obtain ⟨κ, a, -, hspan', hli⟩ := exists_linearIndependent' K L
  rw [hspan] at hspan'
  let e : κ ≃ Fin (finrank K V) := (Basis.mk hli hspan'.ge).indexEquiv (finBasis K V).dualBasis
  refine ⟨a ∘ e.symm, ?_⟩
  have hinj : Function.Injective (LinearMap.pi (L ∘ a ∘ e.symm)) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦
      (hli.comp _ e.symm.injective).eq_zero_of_forall_apply_eq_zero (by simp) fun i ↦
        congrFun hx i
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj⟩

/-- **Functionals vanishing on a common kernel are finite combinations.** On a finite-dimensional
space, a functional `f` vanishing wherever all members of a family `L` vanish is a finite linear
combination `∑ j, c j • L (p j)` of members of the family. -/
theorem exists_eq_sum_smul_of_iInf_ker_le_ker [FiniteDimensional K V] (L : ι → Dual K V)
    {f : Dual K V} (h : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker f) :
    ∃ (n : ℕ) (p : Fin n → ι) (c : Fin n → K), f = ∑ j, c j • L (p j) := by
  obtain ⟨n, c, g, hg⟩ :=
    Submodule.mem_span_set'.1 (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  choose p hp using fun j ↦ (g j).property
  exact ⟨n, p, c, by simp only [hp, hg]⟩

/-- In a module of rank greater than one over a linearly ordered division ring, any two linear
functionals admit a nonzero vector on which both are nonpositive. -/
theorem exists_ne_zero_apply_nonpos {K V : Type*} [DivisionRing K] [LinearOrder K]
    [IsOrderedAddMonoid K] [AddCommGroup V] [Module K V]
    (h : 1 < Module.rank K V) (f₁ f₂ : Dual K V) :
    ∃ v : V, v ≠ 0 ∧ f₁ v ≤ 0 ∧ f₂ v ≤ 0 := by
  have hnot_inj : ¬Function.Injective f₁ := fun hinj => by
    have hrank := f₁.lift_rank_le_of_injective hinj
    rw [Module.rank_self, Cardinal.lift_one, Cardinal.lift_le_one_iff] at hrank
    exact h.not_ge hrank
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := (Submodule.ne_bot_iff _).mp
    (mt LinearMap.ker_eq_bot.mp hnot_inj)
  have hv₀_f₁ : f₁ v₀ = 0 := LinearMap.mem_ker.mp hv₀_mem
  rcases le_total (f₂ v₀) 0 with h2 | h2
  · exact ⟨v₀, hv₀_ne, hv₀_f₁.le, h2⟩
  · exact ⟨-v₀, neg_ne_zero.mpr hv₀_ne, by simp [hv₀_f₁], by simpa using h2⟩

/-- Let `W` be finite-dimensional and let `U` have codimension at most two in `W`. If three
functionals vanish on `U` and each vanishes on its own one of three vectors of `W`, then some
functional is nonnegative on the vector of another. -/
theorem exists_ne_apply_nonneg_of_finrank_le_add_two {K V : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {U W : Submodule K V}
    [FiniteDimensional K W] (hUW : U ≤ W) (hd : finrank K W ≤ finrank K U + 2)
    (l : Fin 3 → Dual K V) (v : Fin 3 → V) (hU : ∀ i, U ≤ (l i).ker) (hv : ∀ i, v i ∈ W)
    (hzero : ∀ i, l i (v i) = 0) : ∃ i j, i ≠ j ∧ 0 ≤ l i (v j) := by
  by_contra! hneg
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUW
  -- Modulo `U`, the vectors `v 0` and `v 1` span `W`.
  have h₀ : v 0 ∉ U := fun h => (hneg 1 0 (by decide)).ne (hU 1 h)
  have h₁ : v 1 ∉ U ⊔ K ∙ v 0 := fun h => (hneg 0 1 (by decide)).ne <|
    sup_le (hU 0) ((Submodule.span_singleton_le_iff_mem _ _).mpr (hzero 0)) h
  have hspan : U ⊔ K ∙ v 0 ⊔ K ∙ v 1 = W :=
    Submodule.eq_of_le_of_finrank_le
      (sup_le (sup_le hUW ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv 0)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv 1)))
      (by rwa [TauCeti.finrank_sup_span_singleton_eq_add_one h₁,
        TauCeti.finrank_sup_span_singleton_eq_add_one h₀])
  obtain ⟨_, hy, b, he⟩ := Submodule.mem_sup_span_singleton.mp (hspan ▸ hv 2)
  obtain ⟨u, hu, a, rfl⟩ := Submodule.mem_sup_span_singleton.mp hy
  -- The coefficients of `v 2` are positive, which contradicts the signs of the third functional.
  have hval (i) : l i (v 2) = a * l i (v 0) + b * l i (v 1) := by
    simp [← he, LinearMap.mem_ker.mp (hU i hu)]
  have hb : 0 < b := pos_of_mul_neg_left
    (by simpa [hval, hzero] using hneg 0 2 (by decide)) (hneg 0 1 (by decide)).le
  have ha : 0 < a := pos_of_mul_neg_left
    (by simpa [hval, hzero] using hneg 1 2 (by decide)) (hneg 1 0 (by decide)).le
  exact (add_neg (mul_neg_of_pos_of_neg ha (hneg 2 0 (by decide)))
    (mul_neg_of_pos_of_neg hb (hneg 2 1 (by decide)))).ne ((hval 2).symm.trans (hzero 2))

end Module.Dual

namespace Matrix

/-- Evaluating a family of linear forms `l` on `ι → R` against a family of vectors `x` multiplies
`Matrix.of x` on the right by `(LinearMap.toMatrix' (LinearMap.pi l))ᵀ`. -/
theorem of_apply_eq_mul_transpose_toMatrix'_pi {R κ ι μ : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (l : μ → Module.Dual R (ι → R)) (x : κ → ι → R) :
    Matrix.of (fun k i ↦ l i (x k)) = Matrix.of x * (LinearMap.toMatrix' (LinearMap.pi l))ᵀ := by
  ext k i
  conv_lhs => rw [of_apply, ← (Pi.basisFun R ι).sum_repr (x k), map_sum]
  simp [Matrix.mul_apply, LinearMap.toMatrix'_apply]

/-- The determinant of `(l i (x k))_{k, i}` for `#ι` linear forms `l` and `#ι` vectors `x` on
`ι → R` equals `(Matrix.of x).det * LinearMap.det (LinearMap.pi l)`. -/
theorem det_of_apply_eq_det_mul_det_pi {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (l : ι → Module.Dual R (ι → R)) (x : ι → ι → R) :
    (Matrix.of fun k i ↦ l i (x k)).det = (Matrix.of x).det * LinearMap.det (LinearMap.pi l) := by
  rw [of_apply_eq_mul_transpose_toMatrix'_pi, det_mul, det_transpose, LinearMap.det_toMatrix']

end Matrix
