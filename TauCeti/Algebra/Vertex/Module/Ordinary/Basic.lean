/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Vertex.Module.Quotient
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Ordinary modules of a vertex operator algebra

A weak module `M` of a vertex operator algebra `V` with conformal vector `ω` carries the
Virasoro operators `L(n) = ω_(n+1)`. Its *weight space* of weight `α` is the actual
eigenspace `M_α = {x | L(0) x = α x}`. An *ordinary module* is a weak module that is the sum
of its weight spaces, each finite-dimensional, with weights truncated from below in every
coset `α + ℤ`: `M_(α+n) = 0` for all sufficiently negative integers `n`. Weights lie in the
scalar field and need not be integers.

Ordinary modules are a condition on a weak module rather than extra data: the grading is
determined by `L(0)`. Consequently every all-mode morphism of weak modules commutes with
`L(0)` and preserves weight spaces, with no grading-compatibility requirement on the map.

We prove the formal closure properties that later constructions (contragredients, Zhu's
algebra, fusion) rest on.

* Every mode-stable submodule `P` of an ordinary module is homogeneous:
  `P = ⨆ α, P ⊓ M_α`.
* The restricted weak module on a stable submodule is ordinary, with weight spaces
  `P_α = P ⊓ M_α`.
* The quotient weak module by a stable submodule is ordinary, with weight spaces
  `(M ⧸ P)_α = q(M_α)` for the quotient map `q`.
* A morphism `f` out of a module `M` spanned by its weight spaces satisfies
  `f(M_α) = f(M) ⊓ N_α`. Hence a sequence of morphisms out of such a module that is exact on the
  underlying spaces is exact on every weight space. Weight-space dimensions are additive in
  short exact sequences whose middle term is ordinary.
* The adjoint module of a vertex operator algebra is ordinary, with integer weights; its
  weight spaces are the grading pieces.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.L`: the Virasoro operator `L(n) = ω_(n+1)` on a weak
  module.
* `TauCeti.FormalVertexAxioms.WeakModule.weightSpace`: the `L(0)`-eigenspace of a weight.
* `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary`: the ordinary-module condition.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.Hom.mapsTo_weightSpace`: morphisms preserve weights.
* `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.iSup_inf_weightSpace_eq`: stable
  submodules of an ordinary module are homogeneous.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_weightSpace`: weight images.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.exact_weightSpaceMap` and
  `TauCeti.FormalVertexAxioms.WeakModule.Hom.finrank_weightSpace_eq_add`: exactness and
  dimension additivity at every weight.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.ext_weightSpaceMap` and
  `TauCeti.FormalVertexAxioms.WeakModule.Hom.bijective_iff_forall_weightSpaceMap`:
  equality and bijectivity of morphisms between weight-spanned modules are detected on weight
  spaces.
* `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.restrict` and
  `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.quotient`: stable submodules and their
  quotients are ordinary.
* `TauCeti.VertexOperatorAlgebraAxioms.isOrdinary_adjointWeakModule`: the adjoint module is
  ordinary.

## References

* J. Lepowsky, H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Section 4.1 (modules for a vertex operator algebra).
* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras
  and modules*, Section 4.1.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N Q : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
  {A : VertexOperatorAlgebraAxioms K V}

/-- The Virasoro operator `L(n) = ω_(n+1)` of a weak module of a vertex operator algebra. -/
def L (B : A.WeakModule M) (n : ℤ) : Module.End K M := (B.field A.conformalVector)[[n + 1]]

/-- `L(n)` is the mode of index `n + 1` of the conformal vector's field. -/
theorem L_def (B : A.WeakModule M) (n : ℤ) :
    B.L n = (B.field A.conformalVector)[[n + 1]] := (rfl)

/-- The weight space of weight `α`: the actual eigenspace of `L(0)` for the eigenvalue `α`. -/
def weightSpace (B : A.WeakModule M) (α : K) : Submodule K M := (B.L 0).eigenspace α

/-- The weight space is the `L(0)`-eigenspace. -/
theorem weightSpace_def (B : A.WeakModule M) (α : K) :
    B.weightSpace α = (B.L 0).eigenspace α := (rfl)

/-- A vector has weight `α` exactly when `L(0)` acts on it by `α`. -/
@[simp]
theorem mem_weightSpace_iff {B : A.WeakModule M} {α : K} {x : M} :
    x ∈ B.weightSpace α ↔ B.L 0 x = α • x :=
  Module.End.mem_eigenspace_iff

/-- Weight spaces for distinct weights are independent. -/
theorem iSupIndep_weightSpace (B : A.WeakModule M) : iSupIndep B.weightSpace :=
  (B.L 0).eigenspaces_iSupIndep

/-- An *ordinary module* of a vertex operator algebra: a weak module that is the sum of its
`L(0)`-weight spaces, each finite-dimensional, such that in each coset `α + ℤ` the weight
spaces vanish for all sufficiently negative integer shifts. -/
structure IsOrdinary (B : A.WeakModule M) : Prop where
  /-- The module is spanned by its `L(0)`-weight spaces. -/
  iSup_weightSpace_eq_top : ⨆ α, B.weightSpace α = ⊤
  /-- Every weight space is finite-dimensional. -/
  finiteDimensional_weightSpace (α : K) : FiniteDimensional K (B.weightSpace α)
  /-- In every coset `α + ℤ`, the weight spaces vanish below some integer shift. -/
  exists_weightSpace_add_eq_bot (α : K) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → B.weightSpace (α + n) = ⊥

/-- An ordinary module is the internal direct sum of its weight spaces. -/
theorem IsOrdinary.isInternal [DecidableEq K] {B : A.WeakModule M} (hB : B.IsOrdinary) :
    DirectSum.IsInternal B.weightSpace :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨B.iSupIndep_weightSpace, hB.iSup_weightSpace_eq_top⟩

/-- A nonzero ordinary module has a weight. -/
theorem IsOrdinary.exists_weightSpace_ne_bot [Nontrivial M] {B : A.WeakModule M}
    (hB : B.IsOrdinary) : ∃ α, B.weightSpace α ≠ ⊥ := by
  by_contra! h
  exact bot_ne_top (α := Submodule K M) (by simpa [h] using hB.iSup_weightSpace_eq_top)

/-! ### Morphisms preserve weights -/

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule Q}

/-- An all-mode morphism intertwines every Virasoro operator. -/
@[simp]
theorem map_L_apply (f : Hom B C) (n : ℤ) (x : M) : f (B.L n x) = C.L n (f x) :=
  f.map_ncoeff_field_apply A.conformalVector (n + 1) x

/-- An all-mode morphism maps each generalized `L(0)`-eigenspace into the generalized
`L(0)`-eigenspace of the target for the same eigenvalue and exponent. -/
theorem mapsTo_genEigenspace_L_zero (f : Hom B C) (α : K) (k : ℕ∞) :
    Set.MapsTo f ((B.L 0).genEigenspace α k) ((C.L 0).genEigenspace α k) :=
  Module.End.mapsTo_genEigenspace_of_comp f.toLinearMap
    (LinearMap.ext fun x ↦ (f.map_L_apply 0 x).symm) α k

/-- An all-mode morphism maps each weight space into the weight space of the same weight. -/
theorem mapsTo_weightSpace (f : Hom B C) (α : K) :
    Set.MapsTo f (B.weightSpace α) (C.weightSpace α) := by
  simpa only [weightSpace_def] using f.mapsTo_genEigenspace_L_zero α 1

/-- The image of a weight space under an all-mode morphism lies in the target weight space. -/
theorem map_weightSpace_le (f : Hom B C) (α : K) :
    (B.weightSpace α).map f.toLinearMap ≤ C.weightSpace α :=
  Submodule.map_le_iff_le_comap.mpr (f.mapsTo_weightSpace α)

/-- The linear map between the weight spaces of weight `α` induced by an all-mode morphism. -/
def weightSpaceMap (f : Hom B C) (α : K) : B.weightSpace α →ₗ[K] C.weightSpace α :=
  f.toLinearMap.restrict (f.mapsTo_weightSpace α)

/-- The induced map on weight spaces is the morphism itself. -/
@[simp]
theorem coe_weightSpaceMap_apply (f : Hom B C) (α : K) (x : B.weightSpace α) :
    (f.weightSpaceMap α x : N) = f x := (rfl)

/-- The identity morphism induces the identity on every weight space. -/
@[simp]
theorem weightSpaceMap_id (B : A.WeakModule M) (α : K) :
    (Hom.id B).weightSpaceMap α = LinearMap.id := by
  ext x
  simp

/-- Induced maps on weight spaces are compatible with composition. -/
theorem weightSpaceMap_comp (g : Hom C D) (f : Hom B C) (α : K) :
    (g.comp f).weightSpaceMap α = g.weightSpaceMap α ∘ₗ f.weightSpaceMap α := by
  ext x
  simp

/-- The zero morphism induces the zero map on every weight space. -/
@[simp]
theorem weightSpaceMap_zero (α : K) :
    (0 : Hom B C).weightSpaceMap α = 0 := by
  ext x
  simp

/-- The induced map on weight spaces is additive in the morphism. -/
@[simp]
theorem weightSpaceMap_add (f g : Hom B C) (α : K) :
    (f + g).weightSpaceMap α = f.weightSpaceMap α + g.weightSpaceMap α := by
  ext x
  simp

/-- The induced map on weight spaces commutes with negation of morphisms. -/
@[simp]
theorem weightSpaceMap_neg (f : Hom B C) (α : K) :
    (-f).weightSpaceMap α = -f.weightSpaceMap α := by
  ext x
  simp

/-- The induced map on weight spaces commutes with subtraction of morphisms. -/
@[simp]
theorem weightSpaceMap_sub (f g : Hom B C) (α : K) :
    (f - g).weightSpaceMap α = f.weightSpaceMap α - g.weightSpaceMap α := by
  ext x
  simp

/-- Taking the induced map on weight spaces commutes with scalar multiplication of morphisms. -/
@[simp]
theorem weightSpaceMap_smul (r : K) (f : Hom B C) (α : K) :
    (r • f).weightSpaceMap α = r • f.weightSpaceMap α := by
  ext x
  simp

/-- A morphism is injective on a weight space exactly when the weight space meets its kernel
trivially. -/
theorem injective_weightSpaceMap_iff (f : Hom B C) (α : K) :
    Function.Injective (f.weightSpaceMap α) ↔
      Disjoint (B.weightSpace α) (LinearMap.ker f.toLinearMap) :=
  LinearMap.injective_restrict_iff (f.mapsTo_weightSpace α)

/-- A morphism is surjective on a weight space exactly when it maps the weight space of its source
onto that of its target. -/
theorem surjective_weightSpaceMap_iff (f : Hom B C) (α : K) :
    Function.Surjective (f.weightSpaceMap α) ↔
      Set.SurjOn f (B.weightSpace α) (C.weightSpace α) :=
  (f.mapsTo_weightSpace α).restrict_surjective_iff

/-- An injective morphism is injective on every weight space. -/
theorem injective_weightSpaceMap {f : Hom B C} (hf : Function.Injective f) (α : K) :
    Function.Injective (f.weightSpaceMap α) := fun x y h ↦
  Subtype.ext (hf (by simpa using congrArg Subtype.val h))

end Hom

/-! ### Stable submodules -/

/-- A stable subspace is preserved by every Virasoro operator. -/
theorem IsStable.mapsTo_L {B : A.WeakModule M} {P : Submodule K M} (hP : B.IsStable P)
    (n : ℤ) : Set.MapsTo (B.L n) P P :=
  fun x hx ↦ (B.isStable_iff P).1 hP A.conformalVector (n + 1) x hx

/-- **Stable submodules are homogeneous.** The part of a stable subspace lying in the span of
the weight spaces is the sum of its intersections with the weight spaces. -/
theorem IsStable.inf_iSup_weightSpace {B : A.WeakModule M} {P : Submodule K M}
    (hP : B.IsStable P) : P ⊓ ⨆ α, B.weightSpace α = ⨆ α, P ⊓ B.weightSpace α := by
  simpa only [ciInf_const, weightSpace_def] using
    P.inf_iSup_iInf_eigenspace (f := fun _ : Unit ↦ B.L 0) (fun _ ↦ hP.mapsTo_L 0)
      (fun α _ ↦ α)

/-- **Stable submodules of an ordinary module are homogeneous**: every stable subspace is the
sum of its intersections with the weight spaces. -/
theorem IsOrdinary.iSup_inf_weightSpace_eq {B : A.WeakModule M} (hB : B.IsOrdinary)
    {P : Submodule K M} (hP : B.IsStable P) : ⨆ α, P ⊓ B.weightSpace α = P := by
  rw [← hP.inf_iSup_weightSpace, hB.iSup_weightSpace_eq_top, inf_top_eq]

/-- On a stable subspace, the restricted Virasoro operators are the ambient ones. -/
@[simp]
theorem coe_L_restrict_apply (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P)
    (n : ℤ) (x : P) : ((B.restrict P hP).L n x : M) = B.L n x :=
  B.coe_ncoeff_restrict_apply P hP A.conformalVector (n + 1) x

/-- The weight spaces of the restricted module are the ambient weight spaces pulled back
along the inclusion. -/
theorem weightSpace_restrict (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P)
    (α : K) : (B.restrict P hP).weightSpace α = (B.weightSpace α).comap P.subtype := by
  simp only [weightSpace_def]
  exact genEigenspace_eq_comap_of_intertwine P.injective_subtype
    (fun x ↦ B.coe_L_restrict_apply P hP 0 x) α 1

/-- The weight spaces of the restricted module are, inside the ambient module, the
intersections `P ⊓ M_α`. -/
theorem map_subtype_weightSpace_restrict (B : A.WeakModule M) (P : Submodule K M)
    (hP : B.IsStable P) (α : K) :
    ((B.restrict P hP).weightSpace α).map P.subtype = P ⊓ B.weightSpace α := by
  rw [weightSpace_restrict, Submodule.map_comap_subtype]

/-- The restriction of an ordinary module to a stable subspace is ordinary. -/
theorem IsOrdinary.restrict {B : A.WeakModule M} (hB : B.IsOrdinary) {P : Submodule K M}
    (hP : B.IsStable P) : (B.restrict P hP).IsOrdinary where
  iSup_weightSpace_eq_top := by
    apply Submodule.map_injective_of_injective P.injective_subtype
    rw [Submodule.map_iSup, Submodule.map_subtype_top]
    simpa only [map_subtype_weightSpace_restrict] using hB.iSup_inf_weightSpace_eq hP
  finiteDimensional_weightSpace α := by
    have := hB.finiteDimensional_weightSpace α
    have : FiniteDimensional K (LinearMap.ker P.subtype) := by
      rw [Submodule.ker_subtype]; infer_instance
    rw [weightSpace_restrict]
    infer_instance
  exists_weightSpace_add_eq_bot α := by
    obtain ⟨n₀, hn₀⟩ := hB.exists_weightSpace_add_eq_bot α
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [weightSpace_restrict, hn₀ n hn, Submodule.comap_bot, Submodule.ker_subtype]

/-! ### Images, exactness and quotients -/

/-- **Weight images.** For a morphism out of a module spanned by its weight spaces, the image of
a weight space is the part of the image lying in the target weight space of the same weight. -/
theorem Hom.map_weightSpace {B : A.WeakModule M} (hB : ⨆ α, B.weightSpace α = ⊤)
    {C : A.WeakModule N} (f : Hom B C) (α : K) :
    (B.weightSpace α).map f.toLinearMap = LinearMap.range f.toLinearMap ⊓ C.weightSpace α := by
  have hrange : LinearMap.range f.toLinearMap = ⨆ β, (B.weightSpace β).map f.toLinearMap := by
    rw [← Submodule.map_iSup, hB, Submodule.map_top]
  -- The images of the weight spaces lie in distinct `L(0)`-eigenspaces of the target, so the
  -- `α`-eigenspace cuts the `α`-summand out of their sum.
  have h := (C.L 0).biSup_inf_genEigenspace_eq_of_mem
    (fun β ↦ (B.weightSpace β).map f.toLinearMap) id (n := 1) (s := Set.univ)
    (fun β _ ↦ f.map_weightSpace_le β) (Set.mem_univ α) fun _ _ h ↦ h
  simp only [Set.mem_univ, iSup_pos, id] at h
  rw [hrange, weightSpace_def C α]
  exact h.symm

/-- A surjective morphism out of a module spanned by its weight spaces is surjective on every
weight space. -/
theorem Hom.surjective_weightSpaceMap {B : A.WeakModule M} (hB : ⨆ α, B.weightSpace α = ⊤)
    {C : A.WeakModule N} {f : Hom B C} (hf : Function.Surjective f) (α : K) :
    Function.Surjective (f.weightSpaceMap α) := by
  intro y
  have hy : (y : N) ∈ (B.weightSpace α).map f.toLinearMap := by
    rw [Hom.map_weightSpace hB f α, LinearMap.range_eq_top.mpr hf, top_inf_eq]
    exact y.property
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
  exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxy)⟩

/-- Morphisms out of a module spanned by its weight spaces that agree on every weight space are
equal. -/
theorem Hom.ext_weightSpaceMap {B : A.WeakModule M} (hB : ⨆ α, B.weightSpace α = ⊤)
    {C : A.WeakModule N} {f g : Hom B C}
    (h : ∀ α, f.weightSpaceMap α = g.weightSpaceMap α) : f = g :=
  Submodule.hom_ext_of_iSup_eq_top hB fun α x hx ↦
    congrArg Subtype.val (LinearMap.congr_fun (h α) ⟨x, hx⟩)

/-- **Injectivity is detected on weight spaces** for morphisms out of a module spanned by its
weight spaces. -/
theorem Hom.injective_iff_forall_weightSpaceMap {B : A.WeakModule M}
    (hB : ⨆ α, B.weightSpace α = ⊤) {C : A.WeakModule N} {f : Hom B C} :
    Function.Injective f ↔ ∀ α, Function.Injective (f.weightSpaceMap α) := by
  refine ⟨Hom.injective_weightSpaceMap, fun h ↦ ?_⟩
  -- The kernel is homogeneous, and each of its homogeneous pieces vanishes.
  rw [← Hom.coe_toLinearMap, ← LinearMap.ker_eq_bot, ← inf_top_eq (LinearMap.ker f.toLinearMap),
    ← hB, f.isStable_ker.inf_iSup_weightSpace, iSup_eq_bot]
  exact fun α ↦
    ((f.injective_weightSpaceMap_iff α).mp (h α)).symm.eq_bot

/-- **Surjectivity is detected on weight spaces** for morphisms between modules spanned by their
weight spaces. -/
theorem Hom.surjective_iff_forall_weightSpaceMap {B : A.WeakModule M}
    (hB : ⨆ α, B.weightSpace α = ⊤) {C : A.WeakModule N} (hC : ⨆ α, C.weightSpace α = ⊤)
    {f : Hom B C} :
    Function.Surjective f ↔ ∀ α, Function.Surjective (f.weightSpaceMap α) := by
  refine ⟨Hom.surjective_weightSpaceMap hB, fun h ↦ ?_⟩
  rw [← Hom.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff, ← hC]
  exact iSup_le fun α ↦
    ((f.surjective_weightSpaceMap_iff α).mp (h α)).subset_range

/-- A morphism between modules spanned by their weight spaces is bijective exactly when it is
bijective on every weight space. -/
theorem Hom.bijective_iff_forall_weightSpaceMap {B : A.WeakModule M}
    (hB : ⨆ α, B.weightSpace α = ⊤) {C : A.WeakModule N} (hC : ⨆ α, C.weightSpace α = ⊤)
    {f : Hom B C} :
    Function.Bijective f ↔ ∀ α, Function.Bijective (f.weightSpaceMap α) := by
  simp only [Function.Bijective, forall_and, f.injective_iff_forall_weightSpaceMap hB,
    f.surjective_iff_forall_weightSpaceMap hB hC]

/-- **Exactness at each weight.** If two composable morphisms, the first out of a module spanned
by its weight spaces, are exact on the underlying spaces, then they are exact on the weight
spaces of every weight. -/
theorem Hom.exact_weightSpaceMap {B : A.WeakModule M} (hB : ⨆ α, B.weightSpace α = ⊤)
    {C : A.WeakModule N} {D : A.WeakModule Q} {f : Hom B C} {g : Hom C D}
    (hfg : Function.Exact f g) (α : K) :
    Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α) := by
  intro y
  constructor
  · intro hy
    have hy' : (y : N) ∈ (B.weightSpace α).map f.toLinearMap := by
      rw [Hom.map_weightSpace hB f α]
      refine ⟨?_, y.property⟩
      obtain ⟨x, hx⟩ := (hfg y).1 (by simpa using congrArg Subtype.val hy)
      exact ⟨x, hx⟩
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((hfg _).2 ⟨x, rfl⟩)

/-- **Weight-space dimensions are additive in short exact sequences** whose middle term is spanned
by its weight spaces, at every weight where the middle weight space is finite-dimensional. -/
theorem Hom.finrank_weightSpace_eq_add {B : A.WeakModule M} {C : A.WeakModule N}
    (hC : ⨆ α, C.weightSpace α = ⊤) {D : A.WeakModule Q} {f : Hom B C} {g : Hom C D}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (α : K) [FiniteDimensional K (C.weightSpace α)] :
    Module.finrank K (C.weightSpace α) =
      Module.finrank K (B.weightSpace α) + Module.finrank K (D.weightSpace α) := by
  -- As `f` is injective, a preimage of a weight vector is a weight vector, so exactness at the
  -- weight `α` does not need `B` to be spanned by its weight spaces.
  have hexact : Function.Exact (f.weightSpaceMap α) (g.weightSpaceMap α) := by
    refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (hfg y).1 (by simpa using congrArg Subtype.val hy)
      have hxα : x ∈ B.weightSpace α := mem_weightSpace_iff.2 <| hf <| by
        rw [f.map_L_apply, map_smul, hx, mem_weightSpace_iff.1 y.property]
      exact ⟨⟨x, hxα⟩, Subtype.ext (by simpa using hx)⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((hfg _).2 ⟨x, rfl⟩)
  rw [← (g.weightSpaceMap α).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (Hom.surjective_weightSpaceMap hC hg α), finrank_top,
    hexact.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Hom.injective_weightSpaceMap hf α), add_comm]

/-- On a quotient by a stable subspace, the Virasoro operators descend from the ambient ones. -/
@[simp]
theorem L_quotient_mk (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P)
    (n : ℤ) (x : M) :
    (B.quotient P hP).L n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (B.L n x) := by
  simpa only [coe_quotientProjection, Submodule.mkQ_apply] using
    ((B.quotientProjection P hP).map_L_apply n x).symm

/-- **Weight spaces of a quotient.** The weight spaces of the quotient of a module spanned by its
weight spaces by a stable subspace are the images of the ambient weight spaces. -/
theorem weightSpace_quotient {B : A.WeakModule M} (hB : ⨆ α, B.weightSpace α = ⊤)
    {P : Submodule K M} (hP : B.IsStable P) (α : K) :
    (B.quotient P hP).weightSpace α = (B.weightSpace α).map P.mkQ := by
  simpa only [toLinearMap_quotientProjection, Submodule.range_mkQ, top_inf_eq] using
    (Hom.map_weightSpace hB (B.quotientProjection P hP) α).symm

/-- The quotient of an ordinary module by a stable subspace is ordinary. -/
theorem IsOrdinary.quotient {B : A.WeakModule M} (hB : B.IsOrdinary) {P : Submodule K M}
    (hP : B.IsStable P) : (B.quotient P hP).IsOrdinary where
  iSup_weightSpace_eq_top := by
    simp only [weightSpace_quotient hB.iSup_weightSpace_eq_top hP, ← Submodule.map_iSup,
      hB.iSup_weightSpace_eq_top, Submodule.map_top, Submodule.range_mkQ]
  finiteDimensional_weightSpace α := by
    have := hB.finiteDimensional_weightSpace α
    rw [weightSpace_quotient hB.iSup_weightSpace_eq_top hP]
    infer_instance
  exists_weightSpace_add_eq_bot α := by
    obtain ⟨n₀, hn₀⟩ := hB.exists_weightSpace_add_eq_bot α
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [weightSpace_quotient hB.iSup_weightSpace_eq_top hP, hn₀ n hn, Submodule.map_bot]

end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperatorAlgebraAxioms

open FormalVertexAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V) [HasUniqueDiv V]

/-- The Virasoro operators of the adjoint module are those of the vertex operator algebra. -/
@[simp]
theorem L_adjointWeakModule (n : ℤ) : A.adjointWeakModule.L n = A.L n := by
  rw [WeakModule.L_def, adjointWeakModule_field, A.L_def]

/-- The weight spaces of the adjoint module at integer weights are the grading pieces. -/
@[simp]
theorem weightSpace_adjointWeakModule_intCast (d : ℤ) :
    A.adjointWeakModule.weightSpace (d : K) = A.grading d := by
  rw [WeakModule.weightSpace_def, L_adjointWeakModule, A.grading_eq_eigenspace_L_zero]

/-- The adjoint module has no nonzero vector of a weight that is not an integer. -/
theorem weightSpace_adjointWeakModule_eq_bot {α : K} (hα : ∀ d : ℤ, (d : K) ≠ α) :
    A.adjointWeakModule.weightSpace α = ⊥ := by
  have hbot := (A.L 0).maxGenEigenspace_eq_bot_of_iSup_eq_top (W := A.grading)
    (g := fun d : ℤ ↦ (d : K))
    (fun d ↦ (A.grading_eq_eigenspace_L_zero d).le.trans
      Module.End.eigenspace_le_maxGenEigenspace)
    A.isInternal_grading.submodule_iSup_eq_top fun d _ ↦ hα d
  rw [WeakModule.weightSpace_def, L_adjointWeakModule, eq_bot_iff, ← hbot]
  exact Module.End.eigenspace_le_maxGenEigenspace

/-- **The adjoint module is ordinary.** A vertex operator algebra is an ordinary module over
itself: its weights are integers, its weight spaces are its finite-dimensional grading pieces,
and its grading is bounded below. -/
theorem isOrdinary_adjointWeakModule : A.adjointWeakModule.IsOrdinary where
  iSup_weightSpace_eq_top := by
    refine top_unique (A.isInternal_grading.submodule_iSup_eq_top.symm.le.trans ?_)
    exact iSup_le fun d ↦ (A.weightSpace_adjointWeakModule_intCast d).symm.le.trans
      (le_iSup _ (d : K))
  finiteDimensional_weightSpace α := by
    by_cases hα : ∃ d : ℤ, (d : K) = α
    · obtain ⟨d, rfl⟩ := hα
      rw [weightSpace_adjointWeakModule_intCast]
      exact A.finiteDimensional_grading d
    · rw [A.weightSpace_adjointWeakModule_eq_bot fun d hd ↦ hα ⟨d, hd⟩]
      infer_instance
  exists_weightSpace_add_eq_bot α := by
    by_cases hα : ∃ d : ℤ, (d : K) = α
    · obtain ⟨d, rfl⟩ := hα
      obtain ⟨N, hN⟩ := A.grading_bounded_below
      refine ⟨N - d, fun n hn ↦ ?_⟩
      rw [← Int.cast_add, weightSpace_adjointWeakModule_intCast, hN _ (by omega)]
    · refine ⟨0, fun n _ ↦ A.weightSpace_adjointWeakModule_eq_bot fun d hd ↦
        hα ⟨d - n, ?_⟩⟩
      rw [Int.cast_sub, hd, add_sub_cancel_right]

end TauCeti.VertexOperatorAlgebraAxioms
