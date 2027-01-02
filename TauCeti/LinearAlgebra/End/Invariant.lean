/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.Prod.Shear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# Endomorphisms on invariant subspaces and quotients

For an endomorphism `g` of a module `M` and a `g`-invariant submodule `W` (an element of Mathlib's
`g.invtSubmodule`), `g` induces endomorphisms of `W` and of `M ⧸ W`. A map intertwining two
endomorphisms pulls invariant submodules back to invariant submodules, and over any ring it
matches the invariant submodules containing its kernel with those in its range.
The annihilator of a `g`-invariant subspace is invariant under the transpose of `g`.

The block upper triangular endomorphism `Module.End.blockTriangular a b x` of `V × W`, the map
`(v, w) ↦ (a v + x w, b w)`, leaves `A × B` invariant when `a` preserves `A`, `b` preserves `B` and
`x` maps `B` into `A`.

## Main definitions

* `Module.End.invtRestrict g hW`, `Module.End.invtQuot g hW`: the endomorphisms that `g` induces on
  a `g`-invariant submodule `W` and on `M ⧸ W`.
* `AlgHom.invtQuot ρ hW`: the action of an algebra on `M ⧸ W` induced by an action `ρ` on `M` which
  leaves `W` invariant.
* `Module.End.invtSubmoduleEquiv e he`: bijection between `g₁.invtSubmodule` and
  `g₂.invtSubmodule` induced by an intertwining semilinear equivalence `e`.

## Main results

* `Submodule.comap_mem_invtSubmodule`: the preimage of an invariant submodule under an
  intertwining map is invariant.
* `LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp`: the range of an injective map `j` is
  `g`-invariant exactly when `g ∘ j = j ∘ a` for some endomorphism `a` of the source;
  `LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective` is the same for any `j`
  with projective source.
* `Module.End.mem_invtSubmodule_of_mul_eq_one`: an Artinian submodule invariant under `f` is
  invariant under every left inverse of `f`.
* `LinearMap.sum_invtSubmodule_comap`: preimage under an intertwining map is a bijection from the
  invariant submodules in its range to those containing its kernel.
* `Submodule.dualAnnihilator_mem_invtSubmodule`,
  `Submodule.dualCoannihilator_mem_invtSubmodule`: annihilators exchange the submodules invariant
  under `g` and under its transpose.
* `Module.End.prod_mem_invtSubmodule_blockTriangular`: `A × B` is invariant under a block map
  whose diagonal blocks preserve `A` and `B` and whose upper right block maps `B` into `A`.
* `Module.End.exists_sylvester_eq`: on a Fitting component `C = ker T` of `g` (with `T` commuting
  with everything that commutes with `g`, and `C` complementary to `range T`), the Sylvester map
  `y ↦ g|_C ∘ y - y ∘ g|_{V / C}` on `Hom(V / C, C)` is surjective.

## References

* Adapted from `src/Lib/LocalGL/Green/HallAlgebra.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.StableSubspace.endOnSub`, `New.StableSubspace.endOnQuot`, `New.StableSubspace.comap`,
  `New.StableSubspace.sum_comap` and `New.fintypeStableSubspace`, here
  stated for `Mathlib`'s `Module.End.invtSubmodule` and with the invariant block first. The
  annihilator lemmas are the invariance steps of the commutativity proof of the `CommRing`
  instance on `New.Hall` there.
* Adapted from grh-lean as above: the injectivity of the Sylvester map on a Fitting component,
  from the proof of `New.Hall.IsCuspidal.exists_charpoly_eq_pow` in
  `src/Lib/LocalGL/Green/CuspidalFunctions.lean`.
-/

public section

open Module

section Semiring

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {g : Module.End R M} {g' : Module.End R M'}

/-- The restriction of `g` to a `g`-invariant submodule `W`. -/
def Module.End.invtRestrict (g : Module.End R M) {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : Module.End R W :=
  g.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).1 hW)

/-- `Module.End.invtRestrict` is `LinearMap.restrict`. -/
theorem Module.End.invtRestrict_def {W : Submodule R M} (hW : W ∈ g.invtSubmodule) :
    g.invtRestrict hW = g.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).1 hW) :=
  (rfl)

/-- The restriction of `g` to `W` acts as `g`. -/
@[simp]
theorem Module.End.coe_invtRestrict_apply {W : Submodule R M} (hW : W ∈ g.invtSubmodule)
    (x : W) : (g.invtRestrict hW x : M) = g x :=
  (rfl)

/-- The preimage of a `g'`-invariant submodule under a map intertwining `g` with `g'` is
`g`-invariant. -/
theorem Submodule.comap_mem_invtSubmodule (p : M →ₗ[R] M') (hp : ∀ x, p (g x) = g' (p x))
    {U : Submodule R M'} (hU : U ∈ g'.invtSubmodule) : U.comap p ∈ g.invtSubmodule :=
  (Module.End.mem_invtSubmodule _).2 fun x hx ↦ by
    simpa [hp] using (Module.End.mem_invtSubmodule _).1 hU hx

-- `g` is bound after `j` in the next two lemmas: an endomorphism is itself a `LinearMap`, so dot
-- notation on `j` would otherwise fill `g`.
/-- The range of an injective linear map `j` is invariant under `g` exactly when `g ∘ j = j ∘ a` for
some endomorphism `a` of the source, which is then the action of `g` in the coordinates `j`. -/
theorem LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp (j : M' →ₗ[R] M)
    (hj : Function.Injective j) {g : Module.End R M} :
    LinearMap.range j ∈ g.invtSubmodule ↔ ∃ a : Module.End R M', g ∘ₗ j = j ∘ₗ a := by
  rw [Module.End.mem_invtSubmodule]
  refine ⟨fun h ↦ ?_, fun ⟨_, ha⟩ ↦ LinearMap.range_le_comap_range_of_comp_eq ha⟩
  let e := LinearEquiv.ofInjective j hj
  exact ⟨e.symm.toLinearMap ∘ₗ g.restrict h ∘ₗ e.toLinearMap, LinearMap.ext fun x ↦ by simp [e]⟩

/-- The range of a linear map `j` with projective source is invariant under `g` exactly when
`g ∘ j = j ∘ a` for some endomorphism `a` of the source. Unless `j` is injective, `a` need not be
unique. -/
theorem LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective
    [Module.Projective R M'] (j : M' →ₗ[R] M) {g : Module.End R M} :
    LinearMap.range j ∈ g.invtSubmodule ↔ ∃ a : Module.End R M', g ∘ₗ j = j ∘ₗ a := by
  rw [Module.End.mem_invtSubmodule]
  refine ⟨fun h ↦ ?_, fun ⟨_, ha⟩ ↦ LinearMap.range_le_comap_range_of_comp_eq ha⟩
  -- `g ∘ j` has range in that of `j`, so it factors through `j`.
  exact (TauCeti.exists_comp_eq_of_range_le (a := g ∘ₗ j) (b := j)
    (by rw [LinearMap.range_comp]; exact Submodule.map_le_iff_le_comap.2 h)).imp fun _ ha ↦ ha.symm

/-- Over a finite semiring, an endomorphism of a finite module has finitely many invariant
submodules. -/
instance Module.End.finite_invtSubmodule [Finite R] [Module.Finite R M] (g : Module.End R M) :
    Finite g.invtSubmodule :=
  _root_.Finite.of_injective _ Subtype.val_injective

end Semiring

section Ring

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {g : Module.End R M} {g' : Module.End R M'}

/-- The endomorphism of `M ⧸ W` induced by `g`, for a `g`-invariant submodule `W`. -/
def Module.End.invtQuot (g : Module.End R M) {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : Module.End R (M ⧸ W) :=
  W.mapQ W g ((Module.End.mem_invtSubmodule g).1 hW)

/-- `Module.End.invtQuot` is `Submodule.mapQ`. -/
theorem Module.End.invtQuot_def {W : Submodule R M} (hW : W ∈ g.invtSubmodule) :
    g.invtQuot hW = W.mapQ W g ((Module.End.mem_invtSubmodule g).1 hW) :=
  (rfl)

/-- The map induced on `M ⧸ W` sends the class of `x` to the class of `g x`. -/
@[simp]
theorem Module.End.invtQuot_mk {W : Submodule R M} (hW : W ∈ g.invtSubmodule) (x : M) :
    g.invtQuot hW (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) :=
  (rfl)

/-- The endomorphism of `M ⧸ W` induced by `g` is zero if and only if `g` maps into `W`. -/
theorem Module.End.invtQuot_eq_zero_iff {W : Submodule R M} (hW : W ∈ g.invtSubmodule) :
    g.invtQuot hW = 0 ↔ LinearMap.range g ≤ W := by
  rw [LinearMap.range_le_iff_comap, LinearMap.ext_iff, Submodule.eq_top_iff',
    (Submodule.Quotient.mk_surjective W).forall]
  simp

/-- The action on `M ⧸ W` induced by an action `ρ` of an algebra `D` on `M`, for a submodule `W`
which is invariant under `ρ`. -/
def AlgHom.invtQuot {S D : Type*} [CommSemiring S] [Semiring D] [Algebra S D] [SMul S R]
    [Module S M] [SMulCommClass R S M] [IsScalarTower S R M] (ρ : D →ₐ[S] Module.End R M)
    {W : Submodule R M} (hW : ∀ d, W ∈ (ρ d).invtSubmodule) : D →ₐ[S] Module.End R (M ⧸ W) :=
  .ofLinearMap
    { toFun d := (ρ d).invtQuot (hW d)
      map_add' x y := by ext; simp
      map_smul' r x := by ext; simp }
    (by ext; simp) (fun x y ↦ by ext; simp)

/-- An element `d` acts on `M ⧸ W` through the endomorphism induced by `ρ d`. -/
@[simp]
theorem AlgHom.invtQuot_apply {S D : Type*} [CommSemiring S] [Semiring D] [Algebra S D] [SMul S R]
    [Module S M] [SMulCommClass R S M] [IsScalarTower S R M] (ρ : D →ₐ[S] Module.End R M)
    {W : Submodule R M} (hW : ∀ d, W ∈ (ρ d).invtSubmodule) (d : D) :
    ρ.invtQuot hW d = (ρ d).invtQuot (hW d) :=
  (rfl)

/-- An Artinian submodule invariant under `f`, such as a finite-dimensional subspace, is invariant
under every left inverse `g` of `f`, because `f` maps it onto itself. -/
theorem Module.End.mem_invtSubmodule_of_mul_eq_one {f : Module.End R M} (h : g * f = 1)
    {W : Submodule R M} [IsArtinian R W] (hW : W ∈ f.invtSubmodule) : W ∈ g.invtSubmodule := by
  have hgf : Function.LeftInverse g f := fun x ↦ by
    rw [← mul_apply_eq_comp, h, one_apply_eq_self]
  refine (mem_invtSubmodule_iff_forall_mem_of_mem g).2 fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism (f.invtRestrict hW)
    (fun a b hab ↦ Subtype.ext (hgf.injective (by simpa using congrArg Subtype.val hab))) ⟨y, hy⟩
  have hxy : f x = y := by simpa using congrArg Subtype.val hx
  rw [← hxy, hgf]
  exact x.property

open scoped Classical in
/-- For a map `p` intertwining `g` with `g'`, preimage under `p` is a bijection from the
`g'`-invariant submodules in the range of `p` to the `g`-invariant submodules containing the kernel
of `p`. -/
theorem LinearMap.sum_invtSubmodule_comap {β : Type*} [AddCommMonoid β]
    [Fintype g.invtSubmodule] [Fintype g'.invtSubmodule]
    (p : M →ₗ[R] M') (hp : ∀ x, p (g x) = g' (p x)) (f : g.invtSubmodule → β) :
    ∑ W ∈ Finset.univ.filter (fun W : g.invtSubmodule ↦ LinearMap.ker p ≤ W.val), f W =
      ∑ U ∈ Finset.univ.filter (fun U : g'.invtSubmodule ↦ U.val ≤ LinearMap.range p),
        f ⟨_, Submodule.comap_mem_invtSubmodule p hp U.prop⟩ := by
  -- Image and preimage under `p` are inverse bijections between the two index sets.
  have h_map (W : g.invtSubmodule) : (W : Submodule R M).map p ∈ g'.invtSubmodule := by
    refine (Module.End.mem_invtSubmodule _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, (Module.End.mem_invtSubmodule _).1 W.prop hx, hp x⟩
  refine Finset.sum_nbij' (fun W ↦ ⟨_, h_map W⟩)
    (fun U ↦ ⟨_, Submodule.comap_mem_invtSubmodule p hp U.prop⟩) ?_ ?_ ?_ ?_ ?_
  · simp [LinearMap.map_le_range]
  · simp [LinearMap.ker_le_comap]
  · simp +contextual [Submodule.comap_map_eq]
  · simp +contextual [Submodule.map_comap_eq]
  · simp +contextual [Submodule.comap_map_eq]

end Ring

section Dual

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {g : Module.End R M}

/-- The annihilator of a `g`-invariant submodule is invariant under the transpose of `g`. -/
theorem Submodule.dualAnnihilator_mem_invtSubmodule {W : Submodule R M}
    (hW : W ∈ g.invtSubmodule) : W.dualAnnihilator ∈ Module.End.invtSubmodule g.dualMap := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun φ hφ ↦
    (Submodule.mem_dualAnnihilator _).2 fun w hw ↦ ?_
  simpa using (Submodule.mem_dualAnnihilator _).1 hφ _
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW w hw)

/-- The common zeros of a submodule invariant under the transpose of `g` form a `g`-invariant
submodule. -/
theorem Submodule.dualCoannihilator_mem_invtSubmodule {W : Submodule R (Dual R M)}
    (hW : W ∈ Module.End.invtSubmodule g.dualMap) : W.dualCoannihilator ∈ g.invtSubmodule := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun v hv ↦
    (Submodule.mem_dualCoannihilator _).2 fun φ hφ ↦ ?_
  simpa using (Submodule.mem_dualCoannihilator _).1 hv _
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW φ hφ)

end Dual

/-! ### Block upper triangular endomorphisms -/

namespace Module.End

section BlockTriangular

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- If `A` is `a`-invariant, `B` is `b`-invariant and `x` maps `B` into `A`, then `A × B` is
invariant under the block map `(v, w) ↦ (a v + x w, b w)`. -/
theorem prod_mem_invtSubmodule_blockTriangular {a : Module.End R V} {b : Module.End R W}
    {x : W →ₗ[R] V} {A : Submodule R V} {B : Submodule R W} (hA : A ∈ a.invtSubmodule)
    (hB : B ∈ b.invtSubmodule) (hx : B ≤ A.comap x) :
    A.prod B ∈ (a.blockTriangular b x).invtSubmodule := by
  refine (mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun p hp ↦ ?_
  rw [Submodule.mem_prod] at hp ⊢
  have hA := (mem_invtSubmodule_iff_forall_mem_of_mem _).1 hA
  have hB := (mem_invtSubmodule_iff_forall_mem_of_mem _).1 hB
  exact ⟨by simpa using add_mem (hA _ hp.1) (hx hp.2), by simpa using hB _ hp.2⟩

end BlockTriangular

/-! ### The Sylvester map on a Fitting component -/

section Sylvester

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Let `T` commute with every map commuting with `g`, with `C = ker T` complementary to
`range T` (a Fitting component). Then the Sylvester map `y ↦ g|_C ∘ y - y ∘ g|_{V / C}` is
injective, hence surjective. -/
theorem exists_sylvester_eq {g T : Module.End k V} {C : Submodule k V}
    (hC : C ∈ g.invtSubmodule) (hCT : LinearMap.ker T = C) (hN : IsCompl C (LinearMap.range T))
    (hT : ∀ Y : Module.End k V, Commute Y g → Commute Y T) (x : (V ⧸ C) →ₗ[k] C) :
    ∃ y : (V ⧸ C) →ₗ[k] C, g.invtRestrict hC ∘ₗ y - y ∘ₗ g.invtQuot hC = x := by
  let S : ((V ⧸ C) →ₗ[k] C) →ₗ[k] ((V ⧸ C) →ₗ[k] C) :=
    { toFun y := g.invtRestrict hC ∘ₗ y - y ∘ₗ g.invtQuot hC
      map_add' y y' := by rw [LinearMap.comp_add, LinearMap.add_comp]; abel
      map_smul' c y := by ext; simp [smul_sub] }
  suffices h_inj : Function.Injective S by
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 h_inj x
    exact ⟨y, hy⟩
  refine (injective_iff_map_eq_zero S).2 fun y hy ↦ ?_
  have hy' (v : V) : (y (Submodule.Quotient.mk (g v)) : V) = g (y (Submodule.Quotient.mk v)) := by
    have := congrArg (fun z ↦ ((z (Submodule.Quotient.mk v) : C) : V)) (sub_eq_zero.1 hy)
    simpa [S] using this.symm
  -- `y` read on `V` commutes with `g`, hence with `T`; it kills `C` and `range T`.
  let Y : Module.End k V := C.subtype ∘ₗ y ∘ₗ C.mkQ
  have hYT := hT Y (LinearMap.ext fun v ↦ by simp [Y, hy'])
  have hY : Y = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨c, hc, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hN.sup_eq_top ▸ Submodule.mem_top :
      v ∈ C ⊔ LinearMap.range T)
    have hYc : Y c = 0 := by simp [Y, (Submodule.Quotient.mk_eq_zero C).2 hc]
    have hYw : Y (T w) = 0 := by
      rw [hYT.apply_apply, ← LinearMap.mem_ker, hCT]
      exact (y (C.mkQ w)).prop
    simp [map_add, hYc, hYw]
  ext v
  simpa [Y] using LinearMap.congr_fun hY v

end Sylvester

/-- A `σ`-semilinear equivalence intertwining `g₁` and `g₂` induces a bijection between their
invariant submodules via `Submodule.orderIsoMapComap`. -/
def invtSubmoduleEquiv {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) :
    g₁.invtSubmodule ≃ g₂.invtSubmodule :=
  (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun W ↦ by
    constructor
    · rintro hW _ ⟨x, hx, rfl⟩
      exact ⟨g₁ x, hW hx, he x⟩
    · intro hW x hx
      obtain ⟨y, hy, hyx⟩ := hW ⟨x, hx, rfl⟩
      have hgy : g₁ x = y := e.injective (by simpa [he x] using hyx.symm)
      simpa [hgy] using hy

/-- The underlying submodule of `Module.End.invtSubmoduleEquiv e he W` is
`W.val.map e.toLinearMap`. -/
@[simp]
theorem invtSubmoduleEquiv_apply {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₁.invtSubmodule) :
    (invtSubmoduleEquiv e he W).val = W.val.map e.toLinearMap := (rfl)

/-- The underlying submodule of `(Module.End.invtSubmoduleEquiv e he).symm W` is
`W.val.comap e.toLinearMap`. -/
@[simp]
theorem invtSubmoduleEquiv_symm_apply {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R₁ V₁] [AddCommMonoid V₂] [Module R₂ V₂]
    {g₁ : Module.End R₁ V₁} {g₂ : Module.End R₂ V₂}
    (e : V₁ ≃ₛₗ[σ] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₂.invtSubmodule) :
    ((invtSubmoduleEquiv e he).symm W).val = W.val.comap e.toLinearMap := (rfl)

end Module.End
