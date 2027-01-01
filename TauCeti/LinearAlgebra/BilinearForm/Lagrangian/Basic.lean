/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.Algebra.DirectSum.IsCompl
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Lagrangians of bilinear forms over rings

A Lagrangian is a direct summand equal to its right orthogonal complement. For perfect
forms on finite projective modules this condition survives arbitrary scalar extension,
including reduction modulo a prime. This is what allows extension of scalars to respect
metabolic relations without assuming flatness of the coefficient algebra.

Lagrangians are carried to Lagrangians by isometries (`LinearMap.BilinForm.IsLagrangian.map`),
a product of Lagrangians is a Lagrangian of the orthogonal sum
(`LinearMap.BilinForm.IsLagrangian.prod`), and the diagonal is a Lagrangian of `B ⊕ -B` when `B`
has trivial right radical (`LinearMap.BilinForm.isLagrangian_diagonal`).

Over a field, a Lagrangian `N'` of a reflexive form `C` on a finite-dimensional space can be
cancelled from a Lagrangian `N` of an orthogonal sum `B ⊕ C`: the vectors `x` such that `(x, a)`
lies in `N` for some `a` in `N'` form a Lagrangian of `B`
(`LinearMap.BilinForm.IsLagrangian.map_fst_inf_prod`). The space of `B` can have infinite dimension.
This is sublagrangian reduction along `0 ⊕ N'`; compare Milnor and Husemoller, *Symmetric Bilinear
Forms*, Chapter I.
-/

public section

namespace LinearMap.BilinForm

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : LinearMap.BilinForm R M} {L : Submodule R M}

/-- A Lagrangian for `B` is a complemented submodule equal to its right orthogonal.
Over a ring, complemented means a direct summand. No symmetry or nonsingularity of the
ambient form is part of this predicate. -/
structure IsLagrangian (B : LinearMap.BilinForm R M) (L : Submodule R M) : Prop where
  /-- The submodule admits a complement. -/
  isComplemented : IsComplemented L
  /-- The right orthogonal complement is the Lagrangian itself. -/
  orthogonal_eq : B.orthogonal L = L

/-- The two conditions defining a bilinear Lagrangian. -/
theorem isLagrangian_iff : B.IsLagrangian L ↔ IsComplemented L ∧ B.orthogonal L = L :=
  ⟨fun h ↦ ⟨h.isComplemented, h.orthogonal_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- If `L` and `K` are complementary submodules, each orthogonal to itself, for a form with
trivial right radical, then `K` is its own right orthogonal. -/
theorem orthogonal_eq_of_isCompl (hB : B.SeparatingRight) {K : Submodule R M} (h : IsCompl L K)
    (hL : L ≤ B.orthogonal L) (hK : K ≤ B.orthogonal K) : B.orthogonal K = K := by
  refine le_antisymm (fun x hx ↦ ?_) hK
  obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top (x := x))
  have h0 : l = 0 := hB l fun y ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top (x := y))
    have h1 : B b (l + k) = 0 := hx b hb
    have h2 : B b k = 0 := hK hk b hb
    have h3 : B a l = 0 := hL hl a ha
    rw [map_add, h2, add_zero] at h1
    rw [map_add, LinearMap.add_apply, h3, h1, add_zero]
  rw [h0, zero_add]
  exact hk

/-- A vector belongs to a Lagrangian exactly when it is right orthogonal to it. -/
theorem IsLagrangian.mem_iff (h : B.IsLagrangian L) {y : M} :
    y ∈ L ↔ ∀ x ∈ L, B x y = 0 := by
  rw [← mem_orthogonal_iff, h.orthogonal_eq]

variable {N : Type*} [AddCommMonoid N] [Module R N] {B' : LinearMap.BilinForm R N}

/-- The image of a Lagrangian under an isometry is a Lagrangian. -/
theorem IsLagrangian.map (hL : B.IsLagrangian L) (e : B.IsometryEquiv B') :
    B'.IsLagrangian (L.map e.toLinearEquiv.toLinearMap) where
  isComplemented := by
    obtain ⟨P, h⟩ := hL.isComplemented
    exact ⟨_, Submodule.isCompl_map e.toLinearEquiv h⟩
  orthogonal_eq := (e.map_orthogonal L).symm.trans
    (congrArg (Submodule.map e.toLinearEquiv.toLinearMap) hL.orthogonal_eq)

/-- The product of Lagrangians is a Lagrangian of the orthogonal sum. -/
theorem IsLagrangian.prod {K : Submodule R N} (hL : B.IsLagrangian L) (hK : B'.IsLagrangian K) :
    (B.prod B').IsLagrangian (L.prod K) where
  isComplemented := by
    obtain ⟨P, hP⟩ := hL.isComplemented
    obtain ⟨P', hP'⟩ := hK.isComplemented
    exact ⟨P.prod P', hP.prod hP'⟩
  orthogonal_eq := by
    ext x
    rw [mem_orthogonal_iff]
    refine ⟨fun h ↦ ⟨hL.mem_iff.2 fun y hy ↦ ?_, hK.mem_iff.2 fun y hy ↦ ?_⟩, fun hx y hy ↦ ?_⟩
    · simpa using h (y, 0) ⟨hy, K.zero_mem⟩
    · simpa using h (0, y) ⟨L.zero_mem, hy⟩
    · rw [prod_apply, hL.mem_iff.mp hx.1 y.1 hy.1, hK.mem_iff.mp hx.2 y.2 hy.2, add_zero]

/-- Two vectors in a Lagrangian pair to zero. -/
theorem IsLagrangian.apply_eq_zero (h : B.IsLagrangian L) {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    B x y = 0 :=
  h.mem_iff.mp hy x hx

/-- A Lagrangian is recovered by contraction after any injective scalar extension. -/
theorem IsLagrangian.comap_mk_baseChange (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (h : B.IsLagrangian L) :
    ((L.baseChange K).restrictScalars R).comap (TensorProduct.mk R K M 1) = L := by
  simpa only [h.orthogonal_eq] using comap_mk_baseChange_orthogonal K B L

end Semiring

/-- The diagonal is a Lagrangian of the orthogonal sum of a form with trivial right radical and
its negative. -/
theorem isLagrangian_diagonal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} (hB : B.SeparatingRight) :
    (B.prod (-B)).IsLagrangian
      (LinearMap.range (LinearMap.prod (LinearMap.id : M →ₗ[R] M) LinearMap.id)) where
  isComplemented := ⟨_, LinearMap.isCompl_range_ker_of_leftInverse (g := LinearMap.fst R M M)
    fun _ ↦ rfl⟩
  orthogonal_eq := by
    ext p
    rw [mem_orthogonal_iff]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have h : p.1 - p.2 = 0 := hB _ fun x ↦ by
        have h := hp (x, x) ⟨x, rfl⟩
        simp only [prod_apply, LinearMap.neg_apply] at h
        rwa [← sub_eq_add_neg, ← map_sub] at h
      exact ⟨p.1, Prod.ext rfl (sub_eq_zero.1 h)⟩
    · rintro ⟨x, rfl⟩ _ ⟨y, rfl⟩
      simp

/-- A Lagrangian of a perfect bilinear form on a finite projective module remains a
Lagrangian after any scalar extension. -/
theorem IsLagrangian.baseChange {R M : Type*} (A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    {B : LinearMap.BilinForm R M} [B.IsPerfPair] {L : Submodule R M} (h : B.IsLagrangian L) :
    (B.baseChange A).IsLagrangian (L.baseChange A) := by
  refine ⟨?_, by rw [orthogonal_baseChange A B h.isComplemented, h.orthogonal_eq]⟩
  obtain ⟨P, hP⟩ := h.isComplemented
  exact ⟨P.baseChange A, (DirectSum.IsInternal.baseChange (S := A) _
    hP.isInternal_pair).isCompl_fin_two⟩

/-- Over a field, let `C` be a reflexive form on a finite-dimensional space. A Lagrangian `N` of
`B ⊕ C` and a Lagrangian `N'` of `C` give the Lagrangian of `B` which consists of all `x` such that
`(x, a)` lies in `N` for some `a` in `N'`. -/
theorem IsLagrangian.map_fst_inf_prod {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {B : LinearMap.BilinForm F V}
    {C : LinearMap.BilinForm F W} (hC : C.IsRefl) {N : Submodule F (V × W)} {N' : Submodule F W}
    (h : (B.prod C).IsLagrangian N) (h' : C.IsLagrangian N') :
    B.IsLagrangian ((N ⊓ Submodule.prod ⊤ N').map (LinearMap.fst F V W)) := by
  refine ⟨exists_isCompl _, le_antisymm (fun x hx ↦ ?_) ?_⟩
  · -- The functional `y ↦ -B y.1 x` on `N` vanishes if `y.2` lies in `N'`, so it is the composition
    -- of the map `f` which sends `y` to the class of `y.2` with a functional `φ` on `W ⧸ N'`.
    let f : N →ₗ[F] W ⧸ N' := N'.mkQ ∘ₗ LinearMap.snd F V W ∘ₗ N.subtype
    obtain ⟨φ, hφ⟩ : -(B.flip x ∘ₗ LinearMap.fst F V W ∘ₗ N.subtype) ∈ range f.dualMap := by
      rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro y hy
      have hy' : (y : V × W).2 ∈ N' := (Submodule.Quotient.mk_eq_zero N').1 hy
      simpa using mem_orthogonal_iff.1 hx _ ⟨y, ⟨y.property, Submodule.mem_top, hy'⟩, rfl⟩
    -- The kernel of `C` lies in `N'`, so `φ` is the pairing with a vector `a` of `W`. Then `a` lies
    -- in `N'` and `(x, a)` lies in `N`.
    obtain ⟨a, ha⟩ : φ ∘ₗ N'.mkQ ∈ range (LinearMap.flip C) := by
      rw [← dualAnnihilator_ker_eq_range_flip, Submodule.mem_dualAnnihilator]
      intro w hw
      have hw' : w ∈ N' := h'.mem_iff.2 fun z _ ↦ hC _ _ <| by
        rw [mem_ker.1 hw, LinearMap.zero_apply]
      simp [(Submodule.Quotient.mk_eq_zero N').2 hw']
    have ha (w : W) : C w a = φ (N'.mkQ w) := LinearMap.congr_fun ha w
    refine ⟨(x, a), ⟨h.mem_iff.2 fun y hy ↦ ?_, Submodule.mem_top, h'.mem_iff.2 fun w hw ↦ ?_⟩, rfl⟩
    · have hy' : φ (N'.mkQ y.2) = -B y.1 x := LinearMap.congr_fun hφ ⟨y, hy⟩
      rw [prod_apply, ha, hy', add_neg_cancel]
    · simp [ha, (Submodule.Quotient.mk_eq_zero N').2 hw]
  · rintro _ ⟨y, ⟨hy, -, hy'⟩, rfl⟩
    refine mem_orthogonal_iff.2 ?_
    rintro _ ⟨z, ⟨hz, -, hz'⟩, rfl⟩
    simpa [h'.apply_eq_zero hz' hy'] using h.apply_eq_zero hz hy

end LinearMap.BilinForm
