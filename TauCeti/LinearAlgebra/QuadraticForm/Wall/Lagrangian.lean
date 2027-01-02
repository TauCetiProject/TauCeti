/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Basic
public import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Dual
import TauCeti.LinearAlgebra.QuadraticForm.Wall.Bilin
import TauCeti.Algebra.Module.Projective.Complement
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Lagrangians of Wall quadratic forms

A *Lagrangian* of a Wall quadratic form is a Lagrangian of its pairing on which the refinement
vanishes. Every Lagrangian is reflexive, and if `ε ^ 2 = 1`, a form on a projective module with a
Lagrangian `L` is isometric to the hyperbolic form on `L`.

## Main definitions

* `TauCeti.WallQuadraticForm.IsLagrangian`.

## Main results

* `TauCeti.WallQuadraticForm.IsLagrangian.isReflexive`: a Lagrangian is reflexive.
* `TauCeti.WallQuadraticForm.isometry_hyperbolic_of_lagrangian`: if `ε ^ 2 = 1`, a form on a
  projective module with a Lagrangian is hyperbolic.
* `TauCeti.WallQuadraticForm.isLagrangian_diagonal`: the diagonal is a Lagrangian of `Q ⊕ -Q`.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, Lemma 5.3.
* A. Ranicki, *Algebraic and Geometric Surgery*, Proposition 11.50.
-/

public section

namespace TauCeti
namespace WallQuadraticForm
variable {R : Type*} [CommRing R] {ε : R} {M N F : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]

/-- A Lagrangian of a Wall quadratic form: a Lagrangian of the pairing on which the refinement
vanishes. -/
structure IsLagrangian (Q : WallQuadraticForm R ε M) (L : Submodule R M) : Prop extends
    Q.pairing.IsLagrangian L where
  /-- The refinement vanishes on the Lagrangian. -/
  refinement_eq_zero : ∀ x ∈ L, Q.refinement x = 0

section Complement
variable {Q : WallQuadraticForm R ε M} {L P : Submodule R M}

/-- A Lagrangian of a Wall form is a reflexive module, so the hyperbolic form on it is defined,
with no finiteness or projectivity assumption on `M`. -/
theorem IsLagrangian.isReflexive (hL : Q.IsLagrangian L) : Module.IsReflexive R L := by
  obtain ⟨P, h⟩ := hL.isComplemented
  have := Q.isPerfPair_pairing
  have : Module.IsReflexive R M := .of_isPerfPair Q.pairing
  exact .of_split L.subtype (L.projectionOnto P h)
    (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left h x)

/-- A complement of a Lagrangian of a form on a projective module can be corrected by a
map into the Lagrangian so that the pairing and the refinement vanish on it. -/
theorem IsLagrangian.exists_isotropic_graph [Module.Projective R M] (hL : Q.IsLagrangian L)
    (h : IsCompl L P) :
    ∃ g : P →ₗ[R] M, (∀ n, g n - n ∈ L) ∧ (∀ n m, Q.pairing (g n) (g m) = 0) ∧
      ∀ n, Q.refinement (g n) = 0 := by
  have := Module.Projective.of_isCompl h.symm
  obtain ⟨β, hpair, hself⟩ := Q.exists_bilin P.subtype
  have := Q.isPerfPair_pairing
  let e := LinearEquiv.ofBijective _ (hL.toIsLagrangian.bijective_compl₁₂_self h)
  let φ : P →ₗ[R] L := e.symm.toLinearMap ∘ₗ (-β)
  have hφ (n m : P) : Q.pairing (φ n) m = -β n m := by
    have h := LinearMap.congr_fun (e.apply_symm_apply ((-β) n)) m
    simp only [e, LinearEquiv.ofBijective_apply, LinearMap.compl₁₂_apply,
      Submodule.subtype_apply, LinearMap.neg_apply] at h
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply, e]
    exact h
  have hφ' (n m : P) : Q.pairing n (φ m) = -(ε * β m n) := by rw [Q.pairing_swap, hφ, mul_neg]
  refine ⟨P.subtype + L.subtype ∘ₗ φ, fun n ↦ ?_, fun n m ↦ ?_, fun n ↦ ?_⟩
  · simp
  · have h0 := hL.apply_eq_zero (φ n).property (φ m).property
    have h1 := hpair n m
    simp only [Submodule.subtype_apply] at h1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_add,
      h0, hφ, hφ', h1]
    abel
  · have h2 := hself n
    simp only [Submodule.subtype_apply] at h2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [Q.refinement_add, hL.refinement_eq_zero _ (φ n).property, h2, hφ']
    simp [TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self]

/-- If `ε ^ 2 = 1`, a form on a projective module with a Lagrangian `L` is isometric to the
hyperbolic form on `L` by an isometry restricting to the identity on `L`. The hyperbolic form
is defined since `L` is reflexive. -/
theorem isometry_hyperbolic_of_lagrangian [Module.Projective R M] (hε : ε ^ 2 = 1)
    (hL : Q.IsLagrangian L) : ∃ (_ : Module.IsReflexive R L)
      (e : Q.IsometryEquiv (hyperbolic R L hε)), ∀ x : L, e.toLinearEquiv x = (x, 0) := by
  have := hL.isReflexive
  refine ⟨this, ?_⟩
  obtain ⟨P, h⟩ := hL.isComplemented
  obtain ⟨g, hg, hgg, hq⟩ := hL.exists_isotropic_graph h
  have := Q.isPerfPair_pairing
  let δ := LinearEquiv.ofBijective _ (hL.toIsLagrangian.bijective_compl₁₂_complement h)
  let ψ : P →ₗ[R] L := (g - P.subtype).codRestrict L hg
  have hψ (n : P) : (ψ n : M) + n = g n := sub_add_cancel (g n) n
  let E : (L × Module.Dual R L) ≃ₗ[R] M :=
    (LinearEquiv.prodComm R L (Module.Dual R L)).trans
      ((δ.symm.skewProd (.refl R L) (ψ ∘ₗ δ.symm.toLinearMap)).trans
        (Submodule.prodEquivOfIsCompl P L h.symm))
  have hE (p : L × Module.Dual R L) : E p = p.1 + g (δ.symm p.2) := by
    simp [E, LinearEquiv.skewProd_apply, ← hψ]
    abel
  have hδ (n : P) (x : L) : Q.pairing (g n) x = δ n x := by
    rw [← hψ, map_add, LinearMap.add_apply, hL.apply_eq_zero (ψ n).property x.property, zero_add]
    simp only [δ, LinearEquiv.ofBijective_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply]
  have hpair (p q : L × Module.Dual R L) : Q.pairing (E p) (E q) = p.2 q.1 + ε * q.2 p.1 := by
    rw [hE, hE]
    simp only [map_add, LinearMap.add_apply, hL.apply_eq_zero p.1.property q.1.property, hgg, hδ,
      Q.pairing_swap (g _) p.1, LinearEquiv.apply_symm_apply]
    abel
  have hself (p : L × Module.Dual R L) :
      Q.refinement (E p) = Ideal.Quotient.mk (Ideal.span {1 - ε}) (p.2 p.1) := by
    rw [hE, Q.refinement_add, hL.refinement_eq_zero _ p.1.property, hq, Q.pairing_swap, hδ,
      LinearEquiv.apply_symm_apply]
    simp [TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self]
  refine ⟨⟨E.symm, fun x y ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [hyperbolic_pairing, ← hpair, E.apply_symm_apply, E.apply_symm_apply]
  · rw [hyperbolic_refinement, ← hself, E.apply_symm_apply]
  · refine E.symm_apply_eq.2 ?_
    rw [hE]
    simp

end Complement

/-- The first summand of a hyperbolic form is orthogonal to itself. -/
private theorem fst_le_orthogonal_hyperbolic [Module.IsReflexive R M] (hε : ε ^ 2 = 1) :
    Submodule.fst R M (Module.Dual R M) ≤
      (hyperbolic R M hε).pairing.orthogonal (Submodule.fst R M (Module.Dual R M)) :=
  fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy ↦ by
    rw [Submodule.mem_fst] at hx hy
    simp [hx, hy]

/-- The second summand of a hyperbolic form is orthogonal to itself. -/
private theorem snd_le_orthogonal_hyperbolic [Module.IsReflexive R M] (hε : ε ^ 2 = 1) :
    Submodule.snd R M (Module.Dual R M) ≤
      (hyperbolic R M hε).pairing.orthogonal (Submodule.snd R M (Module.Dual R M)) :=
  fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy ↦ by
    rw [Submodule.mem_snd] at hx hy
    simp [hx, hy]

/-- The first summand of a hyperbolic form is a Lagrangian. -/
theorem isLagrangian_fst_hyperbolic [Module.IsReflexive R M] (hε : ε ^ 2 = 1) :
    (hyperbolic R M hε).IsLagrangian (Submodule.fst R M (Module.Dual R M)) where
  isComplemented := ⟨_, Submodule.isCompl_fst_snd R M _⟩
  orthogonal_eq := LinearMap.BilinForm.orthogonal_eq_of_isCompl
    (LinearMap.IsPerfPair.separatingRight (hyperbolic R M hε).isPerfPair_pairing)
    (Submodule.isCompl_fst_snd R M _).symm (snd_le_orthogonal_hyperbolic hε)
    (fst_le_orthogonal_hyperbolic hε)
  refinement_eq_zero x hx := by
    rw [Submodule.mem_fst] at hx
    simp [hx]

/-- The second summand of a hyperbolic form is a Lagrangian. -/
theorem isLagrangian_snd_hyperbolic [Module.IsReflexive R M] (hε : ε ^ 2 = 1) :
    (hyperbolic R M hε).IsLagrangian (Submodule.snd R M (Module.Dual R M)) where
  isComplemented := ⟨_, (Submodule.isCompl_fst_snd R M _).symm⟩
  orthogonal_eq := LinearMap.BilinForm.orthogonal_eq_of_isCompl
    (LinearMap.IsPerfPair.separatingRight (hyperbolic R M hε).isPerfPair_pairing)
    (Submodule.isCompl_fst_snd R M _) (fst_le_orthogonal_hyperbolic hε)
    (snd_le_orthogonal_hyperbolic hε)
  refinement_eq_zero x hx := by
    rw [Submodule.mem_snd] at hx
    simp [hx]

/-- The image of a Lagrangian under an isometry is a Lagrangian. -/
theorem IsLagrangian.map {Q : WallQuadraticForm R ε M} {Q' : WallQuadraticForm R ε N}
    {L : Submodule R M} (hL : Q.IsLagrangian L) (e : Q.IsometryEquiv Q') :
    Q'.IsLagrangian (L.map e.toLinearEquiv.toLinearMap) where
  toIsLagrangian := hL.toIsLagrangian.map ⟨e.toLinearEquiv, e.pairing_map⟩
  refinement_eq_zero := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.refinement_map x).trans (hL.refinement_eq_zero x hx)

/-- On a projective module any Lagrangian has a complementary Lagrangian. -/
theorem IsLagrangian.exists_isLagrangian_isCompl [Module.Projective R M]
    {Q : WallQuadraticForm R ε M} {L : Submodule R M} (hL : Q.IsLagrangian L) :
    ∃ K, Q.IsLagrangian K ∧ IsCompl L K := by
  -- The image of the second summand under an isometry with the hyperbolic form.
  have hε := Q.sq_eq_one
  obtain ⟨_, e, he⟩ := isometry_hyperbolic_of_lagrangian hε hL
  have hx (x : L) : e.symm.toLinearEquiv (x, 0) = x := by
    rw [IsometryEquiv.symm_toLinearEquiv, LinearEquiv.symm_apply_eq, he]
  have hmap : (Submodule.fst R L (Module.Dual R L)).map e.symm.toLinearEquiv.toLinearMap = L := by
    rw [← LinearMap.range_inl]
    ext m
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [LinearMap.inl_apply, hx]
      exact x.property
    · intro hm
      exact ⟨_, ⟨⟨m, hm⟩, rfl⟩, hx ⟨m, hm⟩⟩
  refine ⟨_, (isLagrangian_snd_hyperbolic hε).map e.symm, ?_⟩
  have hc := Submodule.isCompl_map e.symm.toLinearEquiv (Submodule.isCompl_fst_snd R L _)
  rwa [hmap] at hc

/-- The diagonal is a Lagrangian of the orthogonal sum of a form and its negative. -/
theorem isLagrangian_diagonal (Q : WallQuadraticForm R ε M) : (Q.prod Q.neg).IsLagrangian
      (LinearMap.range (LinearMap.prod (LinearMap.id : M →ₗ[R] M) LinearMap.id)) where
  toIsLagrangian := by
    rw [prod_pairing, neg_pairing]
    exact LinearMap.BilinForm.isLagrangian_diagonal Q.isPerfPair_pairing.separatingRight
  refinement_eq_zero := by
    rintro _ ⟨x, rfl⟩
    simp

/-- Every submodule of a subsingleton Wall module is Lagrangian. -/
theorem isLagrangian_of_subsingleton [Subsingleton M] (Q : WallQuadraticForm R ε M)
    (L : Submodule R M) : Q.IsLagrangian L := by
  have h : L = ⊥ := Subsingleton.elim _ _
  subst L
  exact ⟨⟨⟨⊤, isCompl_bot_top⟩, Subsingleton.elim _ _⟩,
    fun x _ ↦ by rw [Subsingleton.elim x 0, QuadraticMap.map_zero]⟩

/-- The product of Lagrangians is a Lagrangian of the orthogonal sum. -/
theorem IsLagrangian.prod {Q : WallQuadraticForm R ε M} {S : WallQuadraticForm R ε N}
    {L : Submodule R M} {K : Submodule R N} (hL : Q.IsLagrangian L) (hK : S.IsLagrangian K) :
    (Q.prod S).IsLagrangian (L.prod K) where
  toIsLagrangian := by rw [prod_pairing]; exact hL.toIsLagrangian.prod hK.toIsLagrangian
  refinement_eq_zero x hx := by
    rw [prod_refinement, hL.refinement_eq_zero _ hx.1, hK.refinement_eq_zero _ hx.2, add_zero]

end WallQuadraticForm
end TauCeti
