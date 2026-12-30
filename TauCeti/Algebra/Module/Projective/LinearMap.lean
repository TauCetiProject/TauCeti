/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.LinearMap.HomLength
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.Regular.LinearMap.Divisibility

/-!
# Hom spaces out of a projective module

Let `k` be a field and `A` a `k`-algebra. For a projective `A`-module `P` the functor
`Hom_A(P, -)` is exact, so when `Hom_A(P, M)` is finite-dimensional over `k` its dimension
is the sum of the dimensions of the hom spaces into a submodule of `M` and its quotient.

Exactness of `Hom_A(P, -)` also computes the maps from `P` into a reduction `V ⧸ x • V`, for `A`
an algebra over a commutative ring `R` and any `x : R`: they are the reductions modulo `x` of
the maps `P → V`. Over `R = ℤ_p` and `x = p`, this makes the number of maps from a projective
`ℤ_p[G]`-lattice into the reduction of another lattice a function of the
`ℤ_p`-module of maps between the lattices.

## Main results

* `TauCeti.finrank_linearMap_quotient_add_finrank_linearMap`: additivity of `dim_k Hom_A(P, -)`
  for a projective `P`.
* `TauCeti.compRight_mkQ_surjective`: every map from a projective `P` into `V ⧸ N` lifts to `V`.
* `TauCeti.ker_compRight_mkQ_eq_smul_top`: a map `P → V` vanishes modulo a non-zero-divisor `x`
  exactly when it is `x` times a map.
* `TauCeti.ker_compRight_mkQ_eq_smul_top_of_projective`: the same kernel computation for
  a projective `P` and any scalar `x`.
* `TauCeti.quotientSMulTopLinearMapEquiv`: `Hom_A(P, V) ⧸ x • Hom_A(P, V) ≃ Hom_A(P, V ⧸ x • V)`
  for a projective `P` and any scalar `x`.
* `Module.Finite.linearMap_of_projective`: `Hom_A(P, V)` is finitely generated over `S` when `P`
  is finitely generated and projective over `A` and `V` is finitely generated over `S`.
* `LinearMap.mem_smul_top_of_range_le_smul_top` and
  `LinearMap.mem_smul_top_of_range_le_smul_top_of_fg`: a linear map out of a projective module
  with range in `I • ⊤` lies in `I • ⊤` in the module of linear maps whenever either the domain
  or the ideal `I` is finitely generated.
* `AddMonoidHom.exists_comp_eq_of_projective`: an additive homomorphism out of a projective
  `ℤ`-module, such as `ℤ ^ r`, lifts through every surjection of commutative groups.
-/

public section

namespace TauCeti

section Quotient

variable {R A P V : Type*} [CommSemiring R] [Ring A] [Algebra R A] [AddCommGroup P]
  [Module A P] [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

variable (R P) [Module.Projective A P] in
/-- **Maps from a projective module into a quotient lift.** For `P` projective, every map
`P → V ⧸ N` is the reduction of a map `P → V`. -/
theorem compRight_mkQ_surjective (N : Submodule A V) :
    Function.Surjective (LinearMap.compRight (M := P) R N.mkQ) := fun g ↦
  Module.projective_lifting_property N.mkQ g N.mkQ_surjective

end Quotient

variable {k A P M : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup P] [Module A P] [Module.Projective A P]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k (P →ₗ[A] M)]

variable (k P) in
/-- **`dim_k Hom_A(P, -)` is additive**, for `P` projective and `Hom_A(P, M)` finite-dimensional
over `k`: a submodule and its quotient split the dimension of the hom space out of `P`. Neither
`P` nor `M` needs to be finite-dimensional over `k`. -/
theorem finrank_linearMap_quotient_add_finrank_linearMap (N : Submodule A M) :
    Module.finrank k (P →ₗ[A] M ⧸ N) + Module.finrank k (P →ₗ[A] N)
      = Module.finrank k (P →ₗ[A] M) := by
  have h := length_linearMap_eq_add_of_lift k P N.injective_subtype
    (LinearMap.exact_subtype_mkQ N) (compRight_mkQ_surjective k P N)
  have hfin : Module.length k (P →ₗ[A] M) ≠ ⊤ := Module.length_ne_top
  rw [h, ne_eq, ENat.add_eq_top, not_or] at hfin
  rw [add_comm, ← Module.toNat_length_eq_finrank k (P →ₗ[A] M), h,
    ENat.toNat_add hfin.1 hfin.2, Module.toNat_length_eq_finrank, Module.toNat_length_eq_finrank]

section Reduction

open Pointwise

variable {R A P V : Type*} [Ring A] [AddCommGroup P] [Module A P]
  [AddCommGroup V] [Module A V] {x : R}

section CommSemiring

variable [CommSemiring R] [Algebra R A] [Module R V] [IsScalarTower R A V]

variable (P) in
/-- **Maps into `x • V` are multiples of `x`.** For `x : R` a non-zero-divisor on the `A`-module
`V`, a map `P → V` reduces to zero in `V ⧸ x • V` exactly when it is `x` times a map `P → V`. -/
theorem ker_compRight_mkQ_eq_smul_top (hx : IsSMulRegular V x) :
    LinearMap.ker (LinearMap.compRight (M := P) R
      (Ideal.span {algebraMap R A x} • (⊤ : Submodule A V)).mkQ) = x • ⊤ := by
  ext h
  simp only [LinearMap.mem_ker, hx.linearMap_mem_smul_top_iff, LinearMap.ext_iff,
    LinearMap.compRight_apply, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_span_algebraMap_smul_iff,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top]

variable (P) [Module.Projective A P] in
/-- For `P` projective, a map `P → V` vanishes modulo `x` exactly when it is `x` times a map,
without any regularity assumption on `x`. -/
@[simp]
theorem ker_compRight_mkQ_eq_smul_top_of_projective :
    LinearMap.ker (LinearMap.compRight (M := P) R
      (Ideal.span {algebraMap R A x} • (⊤ : Submodule A V)).mkQ) = x • ⊤ := by
  let N : Submodule A V := Ideal.span {algebraMap R A x} • ⊤
  let sx : V →ₗ[A] N := (DistribSMul.toLinearMap A V x).codRestrict N fun v =>
    (Submodule.mem_span_algebraMap_smul_iff ⊤ x).mpr ⟨v, Submodule.mem_top, rfl⟩
  have hsx : Function.Surjective sx := by
    intro v
    obtain ⟨w, _, hw⟩ := (Submodule.mem_span_algebraMap_smul_iff ⊤ x).mp v.property
    refine ⟨w, Subtype.ext ?_⟩
    simpa only [sx, LinearMap.codRestrict_apply, DistribSMul.toLinearMap_apply] using hw
  ext h
  simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and]
  constructor
  · intro hh
    have hmem : ∀ p, h p ∈ N := fun p =>
      (Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun hh p)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property sx (h.codRestrict N hmem) hsx
    refine ⟨g, ?_⟩
    ext p
    have hp := congrArg Subtype.val (LinearMap.congr_fun hg p)
    simpa only [sx, LinearMap.comp_apply, LinearMap.codRestrict_apply,
      DistribSMul.toLinearMap_apply, LinearMap.smul_apply] using hp
  · rintro ⟨g, rfl⟩
    ext p
    simp only [LinearMap.compRight_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_span_algebraMap_smul_iff ⊤ x).mpr ⟨g p, Submodule.mem_top, rfl⟩

end CommSemiring

variable [CommRing R] [Algebra R A] [Module R V] [IsScalarTower R A V]
  [Module.Projective A P]

variable (P x) in
/-- **Maps from a projective module into a reduction.** Let `A` be an algebra over a commutative
ring `R`, let `P` be a projective `A`-module, and let `x : R`. Composition with `V → V ⧸ x • V`
identifies the maps `P → V ⧸ x • V` with the reductions modulo `x` of the maps `P → V`: every
map lifts because `P` is projective, and a map with values in `x • V` is `x` times a map. -/
noncomputable def quotientSMulTopLinearMapEquiv :
    ((P →ₗ[A] V) ⧸ x • (⊤ : Submodule R (P →ₗ[A] V))) ≃ₗ[R]
      (P →ₗ[A] V ⧸ Ideal.span {algebraMap R A x} • (⊤ : Submodule A V)) :=
  (Submodule.quotEquivOfEq _ _
    (ker_compRight_mkQ_eq_smul_top_of_projective (x := x) P).symm).trans <|
    LinearMap.quotKerEquivOfSurjective _ (compRight_mkQ_surjective R P _)

@[simp]
theorem quotientSMulTopLinearMapEquiv_mk (f : P →ₗ[A] V) :
    quotientSMulTopLinearMapEquiv P x (Submodule.Quotient.mk f) =
      (Ideal.span {algebraMap R A x} • (⊤ : Submodule A V)).mkQ ∘ₗ f := by
  rw [quotientSMulTopLinearMapEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.compRight_apply]

end Reduction

end TauCeti

section Finite

variable {A S P V : Type*} [Ring A] [Ring S] [AddCommGroup P] [Module A P] [AddCommGroup V]
  [Module A V] [Module S V] [SMulCommClass A S V]

/-- **Maps out of a finitely generated projective module form a finitely generated module.** If
`P` is finitely generated and projective over `A` and `V` is finitely generated over `S`, then
`Hom_A(P, V)` is finitely generated over `S`: `P` is a retract of some `Aⁿ`, so `Hom_A(P, V)` is a
quotient of `Hom_A(Aⁿ, V) ≅ Vⁿ`. This extends `Module.Finite.linearMap` from free to projective
`P`. -/
instance Module.Finite.linearMap_of_projective [Module.Finite A P] [Module.Projective A P]
    [Module.Finite S V] : Module.Finite S (P →ₗ[A] V) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  exact .of_surjective (LinearMap.lcomp S V g) fun φ ↦
    ⟨φ ∘ₗ f, by rw [LinearMap.lcomp_apply', LinearMap.comp_assoc, hfg, LinearMap.comp_id]⟩

end Finite

section IdealSMul

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A linear map out of a finitely generated projective module whose range lies in `I • ⊤`
lies in `I • ⊤` inside `M →ₗ[R] N`. -/
theorem LinearMap.mem_smul_top_of_range_le_smul_top [Module.Projective R M] [Module.Finite R M]
    {I : Ideal R} (f : M →ₗ[R] N) (hf : LinearMap.range f ≤ I • ⊤) :
    f ∈ I • (⊤ : Submodule R (M →ₗ[R] N)) := by
  obtain ⟨n, b, φ, hsum⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  rw [f.eq_sum_smulRight hsum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hmem : LinearMap.smulRightₗ (φ j) (f (b j)) ∈
      (I • (⊤ : Submodule R N)).map (LinearMap.smulRightₗ (φ j)) :=
    Submodule.mem_map_of_mem (hf (LinearMap.mem_range_self f (b j)))
  rw [Submodule.map_smul''] at hmem
  exact Submodule.smul_mono le_rfl le_top hmem

/-- A linear map out of a projective module whose range lies in `I • ⊤`, for a finitely
generated ideal `I`, lies in `I • ⊤` inside `M →ₗ[R] N`. -/
theorem LinearMap.mem_smul_top_of_range_le_smul_top_of_fg [Module.Projective R M] {I : Ideal R}
    (hI : I.FG) (f : M →ₗ[R] N) (hf : LinearMap.range f ≤ I • ⊤) :
    f ∈ I • (⊤ : Submodule R (M →ₗ[R] N)) := by
  classical
  obtain ⟨s, hs⟩ := hI
  let p : (s → N) →ₗ[R] N := ∑ a : s, (a : R) • LinearMap.proj a
  have hp_mem (y : s → N) : p y ∈ I • (⊤ : Submodule R N) := by
    simp only [p, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem_smul (hs ▸ Submodule.subset_span a.property) Submodule.mem_top
  have hp_range : LinearMap.range p = I • ⊤ := by
    refine le_antisymm (by rintro _ ⟨y, rfl⟩; exact hp_mem y) ?_
    rw [Submodule.smul_le]
    intro r hr y _
    rw [← hs] at hr
    refine Submodule.span_induction (fun a ha ↦ ⟨Pi.single ⟨a, ha⟩ y, ?_⟩)
      ⟨0, by rw [map_zero, zero_smul]⟩
      (fun _ _ _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂, add_smul]⟩)
      (fun c _ _ ⟨y₁, hy₁⟩ ↦ ⟨c • y₁, by rw [map_smul, hy₁, smul_assoc]⟩) hr
    simp [p, Pi.single_apply]
  have hp_surj : Function.Surjective (p.codRestrict (I • ⊤) hp_mem) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨y, rfl⟩ := hp_range.ge hx
    exact ⟨y, rfl⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (p.codRestrict (I • ⊤) hp_mem)
    (f.codRestrict (I • ⊤) fun x ↦ hf (LinearMap.mem_range_self f x)) hp_surj
  have hfg : f = ∑ a : s, (a : R) • (LinearMap.proj a ∘ₗ g) := by
    ext x
    have hx := congrArg Subtype.val (LinearMap.congr_fun hg x)
    simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, p, LinearMap.coe_sum,
      LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.proj_apply] at hx ⊢
    exact hx.symm
  rw [hfg]
  exact Submodule.sum_mem _ fun a _ ↦
    Submodule.smul_mem_smul (hs ▸ Submodule.subset_span a.property) Submodule.mem_top

end IdealSMul

/-- **Lifting out of a projective `ℤ`-module.** If the commutative group `F` is projective as a
`ℤ`-module, for instance free abelian, every homomorphism `π : F →+ G` lifts through every
surjection `f : B →+ G`. -/
theorem AddMonoidHom.exists_comp_eq_of_projective {F G B : Type*} [AddCommGroup F]
    [AddCommGroup G] [AddCommGroup B] [Module.Projective ℤ F] (π : F →+ G) {f : B →+ G}
    (hf : Function.Surjective f) : ∃ φ : F →+ B, f.comp φ = π := by
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property f.toIntLinearMap π.toIntLinearMap hf
  exact ⟨φ.toAddMonoidHom, AddMonoidHom.ext fun x ↦ LinearMap.congr_fun hφ x⟩
