/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Kernels of finite linear combinations

Given a finite family `v : ι → N` of vectors in an `R`-module `N`, let
`V = Fintype.linearCombination R v : (ι → R) →ₗ[R] N`. Saturation for torsion-free `N` follows
from the quotient torsion-freeness instance in `TauCeti.LinearAlgebra.Quotient.Basic`.

Over a domain `R` with fraction field `K`, a family that spans after extension to `K`
has kernel of rank `#ι - finrank R N` by
`Fintype.finrank_ker_linearCombination_of_span_baseChange`. In particular, if the extended
family spans a plane, the kernel has rank `#ι - 2`.

The kernel of `V` is the module of relations between the `v i`. The last section computes relations
along exact sequences `M₁ → M₂ → M₃`: from generators of `M₁` and relations in `M₂` one gets the
relations in `M₃` (`Function.Exact.ker_linearCombination_comp`), from generators and relations of
`M₁` and `M₃` one gets those of an extension (`Function.Exact.span_range_sumElim_eq_top`,
`Function.Exact.span_range_sumElim_eq_ker_sumElim`), and from generators of `M₂` and relations in
`M₃` one gets generators of `M₁` (`Function.Exact.span_range_eq_top_of_injective`) when `M₁ → M₂` is
injective. Relations between elements of a ring are preserved by flat base change
(`Fintype.span_algebraMap_eq_ker_linearCombination`).
-/

public section

open Module TensorProduct

namespace Fintype

section FractionField

variable {R K N ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup N] [Module R N] [Fintype ι]

/-- If the image of `v` spans `K ⊗[R] N` over `K`, then `ker V` has `R`-rank
`#ι - finrank R N`. -/
theorem finrank_ker_linearCombination_of_span_baseChange {v : ι → N}
    (hspan : Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[R] v i) = ⊤) :
    Module.finrank R (LinearMap.ker (Fintype.linearCombination R v)) =
      Fintype.card ι - Module.finrank R N := by
  let V := Fintype.linearCombination R v
  have htop : (LinearMap.range V).baseChange K = ⊤ := by
    rw [Submodule.baseChange_eq_span, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨v i, Fintype.range_linearCombination R v ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  let : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let e := (Submodule.toBaseChange.toLinearEquiv K (LinearMap.range V)).trans
    (LinearEquiv.ofTop _ htop)
  have hfin_range : Module.finrank R (LinearMap.range V) = Module.finrank R N := by
    rw [← (TensorProduct.isBaseChange R (LinearMap.range V) K).finrank_eq, e.finrank_eq,
      (TensorProduct.isBaseChange R N K).finrank_eq]
  have hfn := (Fintype.linearCombination R v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_range] at hfn
  omega

end FractionField

/-! ### Concrete checks -/

section Checks

-- For an empty sequence of rays (`Fin 0`), the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (v : Fin 0 → N) :
    LinearMap.ker (Fintype.linearCombination R v) = ⊥ := by
  ext x; rw [Submodule.mem_bot, Subsingleton.elim x 0, LinearMap.mem_ker, map_zero]; simp

-- For a single nonzero ray in a torsion-free module, the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) :
    LinearMap.ker (Fintype.linearCombination R ![u]) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, Submodule.mem_bot, smul_eq_zero, hu, or_false]
  exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩

-- For two copies of a nonzero vector, `ker V` consists of `(x₀, x₁)` with `x₀ + x₁ = 0`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) (x : Fin 2 → R) :
    x ∈ LinearMap.ker (Fintype.linearCombination R ![u, u]) ↔ x 0 + x 1 = 0 := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← add_smul,
    smul_eq_zero, hu, or_false]

-- For `m ≥ 1` copies of a nonzero vector `u`, `ker V` has rank `m - 1`.
example {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (hm : 1 ≤ m) {u : N} (hu : u ≠ 0) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) ≤ 1 := by
    rw [Fintype.range_linearCombination, Set.range_const]
    exact (finrank_span_le_card (R := ℤ) ({u} : Set N)).trans (by simp)
  have hge : 1 ≤ Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) := by
    have hu_mem : u ∈ LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)) :=
      ⟨Pi.single ⟨0, hm⟩ 1, by simp [Fintype.linearCombination_apply]⟩
    have hpos : 0 < Module.finrank ℤ
        (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) :=
      Module.finrank_pos_iff.mpr ⟨⟨u, hu_mem⟩, 0, by simp [hu]⟩
    omega
  have hfn := (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hfn
  omega

end Checks

end Fintype

/-! ### Relations between the members of a finite family

The kernel of `Fintype.linearCombination R v` is the module of relations between the members of the
finite family `v`. The lemmas below compute it, and spanning families, along exact sequences. -/

section Relations

variable {R M₁ M₂ M₃ ι κ μ : Type*} [Ring R] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Fintype ι] [Fintype κ] [Fintype μ]

/-- A linear map carries linear combinations of a finite family to linear combinations of its
image. -/
theorem LinearMap.comp_fintypeLinearCombination {S N₁ N₂ : Type*} [Semiring S] [AddCommMonoid N₁]
    [AddCommMonoid N₂] [Module S N₁] [Module S N₂] (f : N₁ →ₗ[S] N₂) (v : ι → N₁) :
    f ∘ₗ Fintype.linearCombination S v = Fintype.linearCombination S (f ∘ v) :=
  LinearMap.ext fun c ↦ by simp [Fintype.linearCombination_apply]

/-- The relations between the members of a finite family, computed after reindexing it along an
equivalence `e`: the basis vector at `j` is sent to the basis vector at `e j`. -/
theorem Fintype.ker_linearCombination_eq_map_comp_equiv {S N : Type*} [Semiring S]
    [AddCommMonoid N] [Module S N] [DecidableEq ι] (e : κ ≃ ι) (v : ι → N) :
    LinearMap.ker (Fintype.linearCombination S v) =
      (LinearMap.ker (Fintype.linearCombination S (v ∘ e))).map
        (Fintype.linearCombination S fun j ↦ Pi.single (e j) (1 : S)) := by
  have h (d : κ → S) :
      Fintype.linearCombination S (fun j ↦ (Pi.single (e j) 1 : ι → S)) d = d ∘ e.symm := by
    funext i
    rw [Fintype.linearCombination_apply, Finset.sum_apply, Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne' (fun h : e j = i ↦ hj (by simp [← h]))]
  ext c
  simp only [Submodule.mem_map, h]
  refine ⟨fun hc ↦ ⟨c ∘ e, (Fintype.comp_mem_ker_linearCombination_iff e v c).mpr hc,
    by ext; simp⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact (Fintype.comp_mem_ker_linearCombination_iff e v _).mp
    (by simpa [Function.comp_assoc] using hd)

omit [Fintype ι] in
/-- If `f` is injective and `f (a j) = φ (r j)`, then the elements of the span of the `r j` killed
by `φ` are the combinations of the `r j` whose coefficients are relations between the `a j`. -/
theorem Fintype.span_range_inf_ker_eq_map (φ : (ι → R) →ₗ[R] M₂) (f : M₁ →ₗ[R] M₂)
    (hf : Function.Injective f) (r : κ → ι → R) (a : κ → M₁) (ha : ∀ j, f (a j) = φ (r j)) :
    Submodule.span R (Set.range r) ⊓ LinearMap.ker φ =
      (LinearMap.ker (Fintype.linearCombination R a)).map (Fintype.linearCombination R r) := by
  rw [← LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hf),
    f.comp_fintypeLinearCombination, show f ∘ a = φ ∘ r from funext ha,
    ← φ.comp_fintypeLinearCombination, LinearMap.ker_comp, Submodule.map_comap_eq,
    Fintype.range_linearCombination]

/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`, and let `a` span `M₁`. The relations between
the `g (v i)` are the first components of the relations in `M₂` between the `v i` and the
`f (a k)`. -/
theorem Function.Exact.ker_linearCombination_comp [DecidableEq ι] {f : M₁ →ₗ[R] M₂}
    {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) (v : ι → M₂) {a : κ → M₁}
    (ha : Submodule.span R (Set.range a) = ⊤) :
    LinearMap.ker (Fintype.linearCombination R (g ∘ v)) =
      (LinearMap.ker (Fintype.linearCombination R (Sum.elim v (f ∘ a)))).map
        (Fintype.linearCombination R (Sum.elim (fun i ↦ Pi.single i (1 : R)) fun _ : κ ↦ 0)) := by
  have hp (d : ι ⊕ κ → R) : Fintype.linearCombination R
      (Sum.elim (fun i ↦ Pi.single i (1 : R)) fun _ : κ ↦ 0) d = d ∘ Sum.inl := by
    ext i
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  ext c
  simp only [LinearMap.mem_ker, ← g.comp_fintypeLinearCombination, LinearMap.comp_apply,
    Submodule.mem_map, hp]
  constructor
  · intro hc
    obtain ⟨z, hz⟩ := (hfg _).mp hc
    obtain ⟨d, rfl⟩ : z ∈ LinearMap.range (Fintype.linearCombination R a) := by
      rw [Fintype.range_linearCombination, ha]
      trivial
    refine ⟨Sum.elim c (-d), ?_, by ext; simp⟩
    simp only [Fintype.linearCombination_apply] at hz ⊢
    simp [← hz]
  · rintro ⟨d, hd, rfl⟩
    refine (hfg _).mpr ⟨-Fintype.linearCombination R a (d ∘ Sum.inr), ?_⟩
    simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr] at hd ⊢
    simp [eq_neg_of_add_eq_zero_left hd]

omit [Fintype κ] in
/-- Let `0 → M₁ → M₂ → M₃` be exact with maps `f` and `g`, let `v` span `M₂`, and let the `r j` span
the relations between the `g (v i)`. Then the elements of `M₁` corresponding to the combinations
`∑ i, r j i • v i` span `M₁`. -/
theorem Function.Exact.span_range_eq_top_of_injective {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hf : Function.Injective f) {v : ι → M₂}
    (hv : Submodule.span R (Set.range v) = ⊤) {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R (g ∘ v)))
    {a : κ → M₁} (ha : ∀ j, f (a j) = Fintype.linearCombination R v (r j)) :
    Submodule.span R (Set.range a) = ⊤ := by
  refine Submodule.map_injective_of_injective hf ?_
  rw [Submodule.map_span, ← Set.range_comp, show f ∘ a = Fintype.linearCombination R v ∘ r from
    funext ha, Set.range_comp, ← Submodule.map_span, hr, ← g.comp_fintypeLinearCombination,
    LinearMap.ker_comp, Submodule.map_comap_eq, Fintype.range_linearCombination, hv, top_inf_eq,
    Submodule.map_top, hfg.linearMap_ker_eq]

omit [Fintype ι] [Fintype κ] in
/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`. If `a` spans `M₁` and the `g (v i)` span
`M₃`, then the `v i` and the `f (a k)` together span `M₂`. -/
theorem Function.Exact.span_range_sumElim_eq_top {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) {v : ι → M₂} (hv : Submodule.span R (Set.range (g ∘ v)) = ⊤)
    {a : κ → M₁} (ha : Submodule.span R (Set.range a) = ⊤) :
    Submodule.span R (Set.range (Sum.elim v (f ∘ a))) = ⊤ := by
  rw [Set.range_comp, ← Submodule.map_span] at hv
  rw [Set.Sum.elim_range, Submodule.span_union, Set.range_comp f, ← Submodule.map_span, ha,
    Submodule.map_top, ← hfg.linearMap_ker_eq, ← Submodule.comap_map_eq, hv, Submodule.comap_top]

omit [Fintype κ] [Fintype μ] in
/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`, let `a` span `M₁`, and let the `r j` span the
relations between the `v i`. If `f (a k) = ∑ i, c k i • v i`, then the `r j` and the `c k` together
span the relations between the `g (v i)`. -/
theorem Function.Exact.span_range_sumElim_eq_ker {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) {v : ι → M₂} {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R v))
    {a : μ → M₁} (ha : Submodule.span R (Set.range a) = ⊤) {c : μ → ι → R}
    (hc : ∀ k, Fintype.linearCombination R v (c k) = f (a k)) :
    Submodule.span R (Set.range (Sum.elim r c)) =
      LinearMap.ker (Fintype.linearCombination R (g ∘ v)) := by
  rw [← g.comp_fintypeLinearCombination, LinearMap.ker_comp, hfg.linearMap_ker_eq,
    ← Submodule.map_top, ← ha, Submodule.map_span, ← Set.range_comp,
    show f ∘ a = Fintype.linearCombination R v ∘ c from (funext hc).symm, Set.range_comp,
    ← Submodule.map_span, Submodule.comap_map_eq, Set.Sum.elim_range, Submodule.span_union, hr,
    sup_comm]

omit [Fintype κ] [Fintype μ] in
/-- Let `0 → M₁ → M₂ → M₃` be exact with maps `f` and `g`. Let the `q l` span the relations between
elements `u i` of `M₁` and the `r j` those between the `g (v k)`, and suppose that
`∑ k, r j k • v k = f (∑ i, c j i • u i)`. Then the relations between the `v k` and the `f (u i)`
are spanned by the `(r j, -c j)` and the `(0, q l)`. -/
theorem Function.Exact.span_range_sumElim_eq_ker_sumElim {ι' : Type*} [Fintype ι']
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) (hf : Function.Injective f)
    {u : ι' → M₁} {q : μ → ι' → R}
    (hq : Submodule.span R (Set.range q) = LinearMap.ker (Fintype.linearCombination R u))
    {v : ι → M₂} {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R (g ∘ v)))
    {c : κ → ι' → R}
    (hc : ∀ j, f (Fintype.linearCombination R u (c j)) = Fintype.linearCombination R v (r j)) :
    Submodule.span R (Set.range (Sum.elim (fun j ↦ Sum.elim (r j) (-c j))
      fun l ↦ Sum.elim (0 : ι → R) (q l))) =
        LinearMap.ker (Fintype.linearCombination R (Sum.elim v (f ∘ u))) := by
  have h (a : ι → R) (b : ι' → R) :
      Fintype.linearCombination R (Sum.elim v (f ∘ u)) (Sum.elim a b) =
        Fintype.linearCombination R v a + f (Fintype.linearCombination R u b) := by
    simp [Fintype.linearCombination_apply]
  refine le_antisymm (Submodule.span_le.mpr ?_) fun d hd ↦ ?_
  · rintro _ ⟨j | l, rfl⟩
    · exact (h _ _).trans (by rw [map_neg, map_neg, hc, add_neg_cancel])
    · have hl : q l ∈ LinearMap.ker (Fintype.linearCombination R u) :=
        hq ▸ Submodule.subset_span ⟨l, rfl⟩
      exact (h _ _).trans (by rw [LinearMap.mem_ker.mp hl, map_zero, map_zero, add_zero])
  obtain ⟨a, b, rfl⟩ : ∃ a b, d = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr d).symm⟩
  rw [LinearMap.mem_ker, h] at hd
  -- the first component is a relation between the `g (v k)`, hence a combination of the `r j`
  have ha : a ∈ Submodule.span R (Set.range r) := by
    rw [hr, ← g.comp_fintypeLinearCombination]
    refine (congrArg g (eq_neg_of_add_eq_zero_left hd)).trans ?_
    rw [map_neg, hfg.apply_apply_eq_zero, neg_zero]
  -- the same combination `(a, -e)` of the `(r j, -c j)` is a relation
  obtain ⟨e, he, hae⟩ : ∃ e, f (Fintype.linearCombination R u e) = Fintype.linearCombination R v a ∧
      Sum.elim a (-e) ∈ Submodule.span R (Set.range fun j ↦ Sum.elim (r j) (-c j)) := by
    clear hd
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact ⟨c j, hc j, Submodule.subset_span ⟨j, rfl⟩⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add a a' _ _ h h' =>
      obtain ⟨⟨e, he, hm⟩, e', he', hm'⟩ := And.intro h h'
      refine ⟨e + e', by simp [he, he'], ?_⟩
      convert Submodule.add_mem _ hm hm' using 1
      ext (i | i) <;> simp [add_comm]
    | smul z a _ h =>
      obtain ⟨e, he, hm⟩ := h
      refine ⟨z • e, by simp [he], ?_⟩
      convert Submodule.smul_mem _ z hm using 1
      ext (i | i) <;> simp
  -- the difference `(0, b + e)` is a combination of the `(0, q l)`
  have hb : b + e ∈ Submodule.span R (Set.range q) := by
    rw [hq, LinearMap.mem_ker]
    exact hf (by rw [map_zero, map_add, map_add, he, add_comm, hd])
  have hz : Sum.elim a b = Sum.elim a (-e) + Sum.elim (0 : ι → R) (b + e) := by
    ext (i | i) <;> simp
  rw [hz, Set.Sum.elim_range, Submodule.span_union]
  refine Submodule.add_mem_sup hae ?_
  have h' := Submodule.mem_map_of_mem
    (f := (LinearEquiv.sumArrowLequivProdArrow ι ι' R R).symm.toLinearMap ∘ₗ
      LinearMap.inr R (ι → R) (ι' → R)) hb
  rw [Submodule.map_span, ← Set.range_comp] at h'
  exact h'

/-- Let the `r j` span the relations between the `v i`. The relations between the combinations
`∑ i, a k i • v i` are the first components of the common relations, over all `i`, between the
coefficients `a k i` and `r j i`. -/
theorem Fintype.ker_linearCombination_linearCombination [DecidableEq μ] {v : ι → M₂}
    {r : κ → ι → R} (hr : Submodule.span R (Set.range r) =
      LinearMap.ker (Fintype.linearCombination R v)) (a : μ → ι → R) :
    LinearMap.ker (Fintype.linearCombination R fun k ↦ Fintype.linearCombination R v (a k)) =
      (⨅ i, LinearMap.ker (Fintype.linearCombination R fun j ↦ Sum.elim a r j i)).map
        (Fintype.linearCombination R (Sum.elim (fun k ↦ Pi.single k (1 : R)) fun _ : κ ↦ 0)) := by
  classical
  have hr' : Function.Exact (Fintype.linearCombination R r) (Fintype.linearCombination R v) :=
    LinearMap.exact_iff.mpr (by rw [Fintype.range_linearCombination, hr])
  refine (hr'.ker_linearCombination_comp a (a := fun j ↦ Pi.single j (1 : R)) ?_).trans ?_
  · exact (congrArg (fun v ↦ Submodule.span R (Set.range v))
      (funext fun j ↦ (Pi.basisFun_apply R κ j).symm)).trans (Pi.basisFun R κ).span_eq
  · congr 1
    ext d
    simp [Fintype.linearCombination_apply, funext_iff, Finset.sum_apply, Function.comp_def]

omit [Fintype κ] in
/-- Let `B` be a flat `A`-algebra and let the `r j` span the relations between the elements `a i` of
`A`. Then their images span the relations between the images of the `a i` in `B`. -/
theorem Fintype.span_algebraMap_eq_ker_linearCombination {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {a : ι → A} {r : κ → ι → A}
    (hr : Submodule.span A (Set.range r) = LinearMap.ker (Fintype.linearCombination A a)) :
    Submodule.span B (Set.range fun j i ↦ algebraMap A B (r j i)) =
      LinearMap.ker (Fintype.linearCombination B fun i ↦ algebraMap A B (a i)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun b hb ↦ ?_
  · rintro _ ⟨j, rfl⟩
    have h : r j ∈ LinearMap.ker (Fintype.linearCombination A a) :=
      hr ▸ Submodule.subset_span ⟨j, rfl⟩
    simpa [Fintype.linearCombination_apply] using congrArg (algebraMap A B) h
  · obtain ⟨k, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A)
      (f := a) (x := b) (by simpa [Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]
        using hb)
    have hcr (j : Fin k) : (fun i ↦ algebraMap A B (c i j)) ∈
        Submodule.span B (Set.range fun j i ↦ algebraMap A B (r j i)) := by
      have h : (fun i ↦ c i j) ∈ Submodule.span A (Set.range r) := by
        rw [hr]
        simpa [Fintype.linearCombination_apply, mul_comm] using hc j
      have h' := Submodule.mem_map_of_mem (f := (Algebra.linearMap A B).compLeft ι) h
      rw [Submodule.map_span, ← Set.range_comp] at h'
      exact Submodule.span_le_restrictScalars A B _ h'
    have hb' : b = ∑ j, y j • fun i ↦ algebraMap A B (c i j) := by
      ext i
      simp [hy i, Algebra.smul_def, mul_comm]
    exact hb' ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcr j)

end Relations
