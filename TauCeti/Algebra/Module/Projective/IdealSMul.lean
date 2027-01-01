/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Multiplying modules by a projective two-sided ideal

Let `I` be a two-sided ideal of a ring `R`. If `I` is projective as a left module, then `I P` is
projective for every projective module `P`. If instead `I` is projective as a right module, then
multiplication by `I` is compatible with kernels of maps to torsionless modules: if linear forms
separate the points of `N`, then `K ∩ I P = I K` for the kernel `K` of every map `P → N`.

For an idempotent ideal `I`, the modules `M` with `I M` projective are closed under extensions. They
are also closed under direct sums and direct summands.

## Main results

* `Module.Projective.ideal_smul_top`: `I P` is projective when `P` is projective and `I` is a
  projective left module.
* `Module.Projective.smul_top_of_exact`: if `0 → L → M → N → 0` is exact, `I` is idempotent, and
  `I L` and `I N` are projective, then so is `I M`.
* `Module.Projective.smul_top_directSum`, `Module.Projective.smul_top_of_split`: the corresponding
  statements for direct sums and direct summands.
* `LinearMap.ker_inf_smul_top_le_smul_ker`: `K ∩ I P ≤ I K` when `N` is torsionless and `I` is a
  projective right module.
-/

public section

open MulOpposite

/-- If a two-sided ideal `I` is projective as a left module, then `I • P` is projective for every
projective module `P`. -/
theorem Module.Projective.ideal_smul_top {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]
    (I : Ideal R) [I.IsTwoSided] [Module.Projective R I] [Module.Projective R P] :
    Module.Projective R ↥(I • (⊤ : Submodule R P)) := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := P)
  -- `I • P` is a retract of the functions with values in `I`.
  have hF : Module.Projective R ↥(Finsupp.submodule fun _ : P ↦ I) := by
    have h := Finsupp.range_mapRange_linearMap I.subtype I.ker_subtype P
    rw [I.range_subtype] at h
    rw [← h]
    exact .of_equiv (LinearEquiv.ofInjective (Finsupp.mapRange.linearMap I.subtype)
      (Finsupp.mapRange_injective _ rfl I.subtype_injective))
  let i : ↥(I • (⊤ : Submodule R P)) →ₗ[R] ↥(Finsupp.submodule fun _ : P ↦ I) :=
    s.restrict fun x hx ↦ (Finsupp.mem_submodule_iff _ _).mpr fun p ↦
      (Module.forall_dual_apply_mem_iff I x).mpr hx (FunLike.evalLinearMap R (P →₀ R) p ∘ₗ s)
  let p : ↥(Finsupp.submodule fun _ : P ↦ I) →ₗ[R] ↥(I • (⊤ : Submodule R P)) :=
    (Finsupp.linearCombination R id).restrict fun c hc ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem_smul ((Finsupp.mem_submodule_iff _ _).mp hc x) trivial
  exact .of_split i p (LinearMap.ext fun x ↦ Subtype.ext (hs x))

/-- A linear map `M → N` restricts to a linear map `I • M → I • N`. -/
private def smulTopRestrict {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : M →ₗ[R] N) :
    ↥(I • (⊤ : Submodule R M)) →ₗ[R] ↥(I • (⊤ : Submodule R N)) :=
  f.restrict fun _ hx ↦ Submodule.smul_top_le_comap_smul_top I f hx

section Idempotent

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {I : Ideal R}

/-- For an idempotent ideal `I`, multiplication by `I` fixes `I • M`. -/
theorem Submodule.smul_top_smul_top_of_mul_self (hI : I * I = I) :
    I • (⊤ : Submodule R ↥(I • (⊤ : Submodule R M))) = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective _)
  rw [Submodule.map_smul'', Submodule.map_subtype_top, ← Submodule.mul_smul, hI]

/-- Let `f : M → N` be surjective with `I • N` projective. Then `I • M` is the sum of a part in the
kernel and a part lifted from `I • N`, both depending linearly on the element. -/
theorem LinearMap.exists_add_eq_of_projective_smul_top {f : M →ₗ[R] N} (hf : Function.Surjective f)
    [Module.Projective R ↥(I • (⊤ : Submodule R N))] :
    ∃ (ρ : ↥(I • (⊤ : Submodule R M)) →ₗ[R] LinearMap.ker f)
      (s : ↥(I • (⊤ : Submodule R N)) →ₗ[R] ↥(I • (⊤ : Submodule R M))),
      ∀ (x : ↥(I • (⊤ : Submodule R M))) (hx : f x ∈ I • (⊤ : Submodule R N)),
        (ρ x : M) + s ⟨f x, hx⟩ = x := by
  let g := smulTopRestrict I f
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← LinearMap.range_eq_top.mpr hf, ← Submodule.map_top, ← Submodule.map_smul''] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hs' (y) : f (s y : M) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  refine ⟨(Submodule.subtype _ - Submodule.subtype _ ∘ₗ s ∘ₗ g).codRestrict _ fun x ↦ ?_, s,
    fun _ _ ↦ sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
  exact sub_eq_zero.mpr (hs' (g x)).symm

/-- Let `I` be an idempotent ideal, and let `L → M → N` be a short exact sequence. If `I • L` and
`I • N` are projective, then so is `I • M`. -/
theorem Module.Projective.smul_top_of_exact (hI : I * I = I) {L : Type*} [AddCommGroup L]
    [Module R L] {j : L →ₗ[R] M} {f : M →ₗ[R] N} (hj : Function.Injective j)
    (hjf : Function.Exact j f) (hf : Function.Surjective f)
    [Module.Projective R ↥(I • (⊤ : Submodule R L))]
    [Module.Projective R ↥(I • (⊤ : Submodule R N))] :
    Module.Projective R ↥(I • (⊤ : Submodule R M)) := by
  obtain ⟨ρ, s, hρ⟩ := LinearMap.exists_add_eq_of_projective_smul_top (I := I) hf
  let e : L ≃ₗ[R] LinearMap.ker f :=
    (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hjf.linearMap_ker_eq.symm)
  let ρ' : ↥(I • (⊤ : Submodule R M)) →ₗ[R] ↥(I • (⊤ : Submodule R L)) :=
    (e.symm.toLinearMap ∘ₗ ρ).codRestrict _ fun x ↦ Submodule.smul_top_le_comap_smul_top I _
      ((Submodule.smul_top_smul_top_of_mul_self hI).ge Submodule.mem_top)
  refine .of_split (ρ'.prod (smulTopRestrict I f)) ((smulTopRestrict I j).coprod s)
    (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have hx : j (e.symm (ρ x)) = ρ x := congrArg Subtype.val (e.apply_symm_apply (ρ x))
  exact (congrArg (· + _) hx).trans (hρ x _)

/-- If `M` is a retract of `N` and `I • N` is projective, then `I • M` is projective. -/
theorem Module.Projective.smul_top_of_split [Module.Projective R ↥(I • (⊤ : Submodule R N))]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (h : p ∘ₗ i = LinearMap.id) :
    Module.Projective R ↥(I • (⊤ : Submodule R M)) :=
  .of_split (smulTopRestrict I i) (smulTopRestrict I p)
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h x))

/-- If `I • N k` is projective for every member of a family, then `I • ⨁ k, N k` is projective. -/
theorem Module.Projective.smul_top_directSum {ι : Type*} (N : ι → Type*)
    [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)]
    [∀ k, Module.Projective R ↥(I • (⊤ : Submodule R (N k)))] :
    Module.Projective R ↥(I • (⊤ : Submodule R (DirectSum ι N))) := by
  classical
  let φ : (DirectSum ι fun k ↦ ↥(I • (⊤ : Submodule R (N k)))) →ₗ[R] DirectSum ι N :=
    DirectSum.lmap fun k ↦ Submodule.subtype _
  have hr : LinearMap.range φ = I • (⊤ : Submodule R (DirectSum ι N)) := by
    refine le_antisymm ?_ (Submodule.smul_le.mpr fun r hr n _ ↦ ?_)
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | of k x =>
        rw [DirectSum.lmap_of]
        exact Submodule.smul_top_le_comap_smul_top I (DirectSum.lof R ι N k) x.property
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · rw [DirectSum.range_lmap]
      intro k _
      exact ⟨⟨r • n k, Submodule.smul_mem_smul hr Submodule.mem_top⟩, rfl⟩
  rw [← hr]
  exact .of_equiv (LinearEquiv.ofInjective φ
    ((DirectSum.lmap_injective _).mpr fun _ ↦ Submodule.subtype_injective _))

end Idempotent

/-- A dual basis `s` of a right module `I` gives coordinates `y a` with `x = ∑ a • y a` for the
elements `x` of `I • P`. They are natural: each linear form `φ` takes the coordinates of `φ x` at
`y a`. -/
private theorem exists_coordinates_of_mem_smul_top {R P : Type*} [Ring R] [AddCommGroup P]
    [Module R P] {I : TwoSidedIdeal R} {s : I →ₗ[Rᵐᵒᵖ] I →₀ Rᵐᵒᵖ}
    (hs : Function.LeftInverse (Finsupp.linearCombination Rᵐᵒᵖ id) s) {x : P}
    (hx : x ∈ I.asIdeal • (⊤ : Submodule R P)) :
    ∃ y : I →₀ P, (y.sum fun a p ↦ (a : R) • p) = x ∧
      ∀ (φ : Module.Dual R P) (h : φ x ∈ I) (a : I), φ (y a) = unop (s ⟨φ x, h⟩ a) := by
  induction hx using Submodule.smul_induction_on' with
  | smul j hj p _ =>
    let j' : I := ⟨j, TwoSidedIdeal.mem_asIdeal.mp hj⟩
    refine ⟨(s j').mapRange (fun r ↦ r.unop • p) (by simp), ?_, fun φ h a ↦ ?_⟩
    · have hj' : ((s j').sum fun a r ↦ (a : R) * r.unop) = j := by
        have h := congrArg (I.subtype : I → R) (hs j')
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
        exact h
      rw [Finsupp.sum_mapRange_index (by simp)]
      simp only [smul_smul]
      rw [← hj', Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    · have h' : (⟨φ (j • p), h⟩ : I) = op (φ p) • j' := Subtype.ext (map_smul φ j p)
      rw [h', map_smul, Finsupp.mapRange_apply, map_smul]
      rfl
  | add x hx y hy ihx ihy =>
    obtain ⟨u, hu, hu'⟩ := ihx
    obtain ⟨v, hv, hv'⟩ := ihy
    refine ⟨u + v, ?_, fun φ h a ↦ ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ ↦ smul_zero _) fun _ ↦ smul_add _, hu, hv]
    · have hI (z : P) (hz : z ∈ I.asIdeal • (⊤ : Submodule R P)) : φ z ∈ I :=
        TwoSidedIdeal.mem_asIdeal.mp <| Submodule.smul_induction_on hz
          (fun r hr n _ ↦ by rw [map_smul]; exact Ideal.mul_mem_right _ _ hr)
          fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb
      have h' : (⟨φ (x + y), h⟩ : I) = ⟨φ x, hI x hx⟩ + ⟨φ y, hI y hy⟩ :=
        Subtype.ext (map_add φ x y)
      rw [h', map_add, add_apply, add_apply, map_add, hu' φ, hv' φ, unop_add]

/-- Let `I` be a two-sided ideal that is projective as a right module, and let `N` be a module
whose points are separated by linear forms. For a linear map `f : P → N`, every element of `I • P`
killed by `f` lies in `I • ker f`. -/
theorem LinearMap.ker_inf_smul_top_le_smul_ker {R P N : Type*} [Ring R] [AddCommGroup P]
    [Module R P] [AddCommGroup N] [Module R N] (I : TwoSidedIdeal R) [Module.Projective Rᵐᵒᵖ I]
    (hN : ∀ n : N, (∀ φ : Module.Dual R N, φ n = 0) → n = 0) (f : P →ₗ[R] N) :
    LinearMap.ker f ⊓ I.asIdeal • (⊤ : Submodule R P) ≤ I.asIdeal • LinearMap.ker f := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := Rᵐᵒᵖ) (P := I)
  rintro x ⟨hxf, hx⟩
  obtain ⟨y, rfl, hy⟩ := exists_coordinates_of_mem_smul_top hs hx
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem_smul a.property (hN _ fun φ ↦ ?_)
  have h0 : (φ ∘ₗ f) (y.sum fun a p ↦ (a : R) • p) = 0 := by
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hxf, map_zero]
  have h := hy (φ ∘ₗ f) (h0 ▸ I.zero_mem) a
  rw [show (⟨_, h0 ▸ I.zero_mem⟩ : I) = 0 from Subtype.ext h0, map_zero] at h
  exact h
