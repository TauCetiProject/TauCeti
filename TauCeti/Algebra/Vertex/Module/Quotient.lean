/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.Restrict
public import TauCeti.Algebra.Vertex.Quotient
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Quotients of weak modules

A subspace stable under every state mode gives a weak module on its canonical linear
quotient. Finite support, proved from field truncation, transports the full Jacobi identity
along the quotient projection. The projection is a module morphism, and every morphism
vanishing on the subspace factors uniquely through it. Morphism kernels are stable.
A morphism vanishes on any initial subspace exactly when it factors uniquely through the
quotient by that subspace's generated all-mode stable closure. Stable quotients commute
with pullback along vertex-algebra morphisms.

The quotient and projection follow Popov and Rastelli's Lean_VOA
`VOA/Modules/ZhuVermaAnArchVModQuot.lean`, together with the stable weak-submodule
theory in `VOA/Modules/WeakModule.lean`, at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. The kernel-stability argument follows the
mode-stable kernel construction used in `AdmissibleGradedComplement` in the same source.

-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator

variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {A : FormalVertexAxioms R V}

private theorem jacobi_left_finite (B : A.WeakModule M) (a b : V) (x : M)
    (m n r : ℤ) : Function.HasFiniteSupport (fun i : ℕ ↦
      Ring.choose m i • ((B.field (((A.field a)[[n + i]]) b))[[m + r - i]]) x) := by
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by simp [hK i hi]

private theorem jacobi_right_finite (B : A.WeakModule M) (a b : V) (x : M)
    (m n r : ℤ) : Function.HasFiniteSupport (fun i : ℕ ↦
      ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((B.field a)[[m + n - i]]) (((B.field b)[[r + i]]) x) -
          (n.negOnePow : ℤ) • ((B.field b)[[n + r - i]]) (((B.field a)[[m + i]]) x))) := by
  obtain ⟨K₁, hK₁⟩ := (B.field b).exists_forall_ncoeff_add_apply_eq_zero x r
  obtain ⟨K₂, hK₂⟩ := (B.field a).exists_forall_ncoeff_add_apply_eq_zero x m
  apply TauCeti.hasFiniteSupport_of_forall_eq_zero (max K₁ K₂)
  intro i hi
  simp [hK₁ i (le_trans (le_max_left _ _) hi), hK₂ i (le_trans (le_max_right _ _) hi)]

/-- A stable subspace gives a quotient weak module satisfying the full Jacobi identity. -/
def quotient (B : A.WeakModule M) (p : Submodule R M) (hB : B.IsStable p) :
    A.WeakModule (M ⧸ p) where
  field :=
    { toFun a := (B.field a).quotient (p := p) ((B.isStable_iff p).1 hB a)
      map_add' a b := by
        refine VertexOperator.ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
        simp
      map_smul' c a := by
        refine VertexOperator.ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
        simp }
  field_vacuum := by
    refine VertexOperator.ext_ncoeff fun n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
    by_cases hn : n = -1 <;> simp [hn, B.field_vacuum]
  jacobi a b q m n r := by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective q
    have map_sum (f : ℕ → M) (hf : Function.HasFiniteSupport f) :
        p.mkQ (∑ᶠ i : ℕ, f i) = ∑ᶠ i : ℕ, p.mkQ (f i) :=
      p.mkQ.toAddMonoidHom.map_finsum hf
    have h := congrArg p.mkQ (B.jacobi a b x m n r)
    rw [map_sum _ (jacobi_left_finite B a b x m n r),
      map_sum _ (jacobi_right_finite B a b x m n r)] at h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
      VertexOperator.ncoeff_quotient_mk_apply]
    simp only [map_zsmul, map_sub] at h
    simpa only [Submodule.mkQ_apply] using h

/-- Each field of the quotient weak module is the field with descended ambient modes. -/
@[simp]
theorem quotient_field_apply (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) (a : V) :
    (B.quotient p hB).field a =
      (B.field a).quotient (p := p) ((B.isStable_iff p).1 hB a) :=
  (rfl)

/-- The canonical quotient projection is a weak-module morphism. -/
def quotientProjection (B : A.WeakModule M) (p : Submodule R M) (hB : B.IsStable p) :
    Hom B (B.quotient p hB) where
  toLinearMap := p.mkQ
  map_ncoeff_field_apply' a n x := by
    simp only [LinearMap.toFun_eq_coe, Submodule.mkQ_apply, quotient_field_apply,
      VertexOperator.ncoeff_quotient_mk_apply]

/-- The quotient projection has the canonical underlying linear quotient map. -/
@[simp]
theorem toLinearMap_quotientProjection (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) : (B.quotientProjection p hB).toLinearMap = p.mkQ := (rfl)

/-- The quotient projection is the canonical quotient function. -/
@[simp]
theorem coe_quotientProjection (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) : ⇑(B.quotientProjection p hB) = p.mkQ := (rfl)

/-- The quotient projection evaluates as the canonical linear quotient map. -/
theorem quotientProjection_apply (B : A.WeakModule M) (p : Submodule R M)
    (hB : B.IsStable p) (x : M) : B.quotientProjection p hB x = p.mkQ x := by rfl

variable {B : A.WeakModule M} {C : A.WeakModule N}

namespace Hom

/-- The kernel of a weak-module morphism is stable under every state mode. -/
theorem isStable_ker (f : Hom B C) : B.IsStable (LinearMap.ker f.toLinearMap) := by
  rw [B.isStable_iff]
  intro a n x hx
  rw [LinearMap.mem_ker, Hom.coe_toLinearMap] at hx ⊢
  rw [f.map_ncoeff_field_apply, hx, map_zero]

/-- A module morphism vanishing on the stable subspace descends to the quotient. -/
def quotientLift (f : Hom B C) (p : Submodule R M) (hB : B.IsStable p)
    (hf : p ≤ LinearMap.ker f.toLinearMap) : Hom (B.quotient p hB) C where
  toLinearMap := p.liftQ f.toLinearMap hf
  map_ncoeff_field_apply' a n q := by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective q
    simp only [quotient_field_apply, Submodule.mkQ_apply, VertexOperator.ncoeff_quotient_mk_apply]
    simp

/-- The descended morphism has the canonical underlying linear quotient lift. -/
@[simp]
theorem toLinearMap_quotientLift (f : Hom B C) (p : Submodule R M) (hB : B.IsStable p)
    (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (f.quotientLift p hB hf).toLinearMap = p.liftQ f.toLinearMap hf := (rfl)

/-- The descended morphism acts by the canonical quotient lift. -/
@[simp]
theorem coe_quotientLift (f : Hom B C) (p : Submodule R M) (hB : B.IsStable p)
    (hf : p ≤ LinearMap.ker f.toLinearMap) :
    ⇑(f.quotientLift p hB hf) = p.liftQ f.toLinearMap hf := (rfl)

/-- The descended morphism evaluates as the original morphism on projected vectors. -/
theorem quotientLift_mkQ (f : Hom B C) (p : Submodule R M) (hB : B.IsStable p)
    (hf : p ≤ LinearMap.ker f.toLinearMap) (x : M) :
    f.quotientLift p hB hf (p.mkQ x) = f x := by
  simp only [coe_quotientLift, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Hom.coe_toLinearMap]

/-- Descending and then composing with the projection recovers the original morphism. -/
@[simp]
theorem quotientLift_comp_quotientProjection (f : Hom B C) (p : Submodule R M)
    (hB : B.IsStable p) (hf : p ≤ LinearMap.ker f.toLinearMap) :
    (f.quotientLift p hB hf).comp (B.quotientProjection p hB) = f := by
  ext x
  simp only [Hom.comp_apply, quotientProjection_apply, quotientLift_mkQ]

end Hom

/-- Morphisms from a quotient agree if their compositions with the projection agree. -/
@[ext high]
theorem _root_.Submodule.weakModuleHom_qext (p : Submodule R M) (hB : B.IsStable p)
    {g h : Hom (B.quotient p hB) C}
    (H : g.comp (B.quotientProjection p hB) = h.comp (B.quotientProjection p hB)) : g = h := by
  apply Hom.toLinearMap_injective
  apply p.linearMap_qext
  simpa only [Hom.toLinearMap_comp, toLinearMap_quotientProjection] using
    congrArg Hom.toLinearMap H

namespace Hom

/-- A morphism vanishes on a stable subspace exactly when it factors uniquely through
its quotient. -/
theorem le_ker_iff_existsUnique_comp_quotientProjection_eq (f : Hom B C)
    (p : Submodule R M) (hB : B.IsStable p) :
    p ≤ LinearMap.ker f.toLinearMap ↔
      ∃! g : Hom (B.quotient p hB) C, g.comp (B.quotientProjection p hB) = f := by
  constructor
  · intro hf
    refine ⟨f.quotientLift p hB hf, f.quotientLift_comp_quotientProjection p hB hf, ?_⟩
    intro g hg
    apply p.weakModuleHom_qext hB
    rw [hg, quotientLift_comp_quotientProjection]
  · rintro ⟨g, hg, -⟩ x hx
    have hzero : p.mkQ x = 0 := by
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero p).mpr hx
    have hx' := DFunLike.congr_fun hg x
    have hf : f x = 0 := by
      simpa only [Hom.comp_apply, quotientProjection_apply, hzero, map_zero] using hx'.symm
    simpa only [LinearMap.mem_ker, Hom.coe_toLinearMap] using hf

/-- Vanishing on the initial subspace is equivalent to unique factorization through the
quotient by its generated all-mode stable subspace. -/
theorem le_ker_iff_existsUnique_comp_stableClosure_quotientProjection_eq (f : Hom B C)
    (p : Submodule R M) :
    p ≤ LinearMap.ker f.toLinearMap ↔
      ∃! g : Hom (B.quotient (B.stableClosure p) (B.isStable_stableClosure p)) C,
        g.comp (B.quotientProjection (B.stableClosure p) (B.isStable_stableClosure p)) = f := by
  rw [← B.stableClosure_le p _ f.isStable_ker]
  exact f.le_ker_iff_existsUnique_comp_quotientProjection_eq _ (B.isStable_stableClosure p)

end Hom

section Pullback

variable {W : Type*} [AddCommGroup W] [Module R W] {C : FormalVertexAxioms R W}

/-- Stable quotients commute with pulling back all state fields. -/
theorem pullback_quotient (B : C.WeakModule M) (f : A.Hom C)
    (p : Submodule R M) (hB : B.IsStable p) :
    (B.quotient p hB).pullback f = (B.pullback f).quotient p (B.isStable_pullback f p hB) := by
  refine WeakModule.ext_ncoeff fun a n x ↦ ?_
  obtain ⟨y, rfl⟩ := p.mkQ_surjective x
  simp only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap,
    quotient_field_apply]

end Pullback

end TauCeti.FormalVertexAxioms.WeakModule
