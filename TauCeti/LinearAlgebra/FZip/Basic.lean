/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.RingTheory.TensorProduct.BaseChange.Semilinear

/-!
# Linear-algebraic `F`-zips and opposite-flag transversality

Let `R` be a commutative ring with an endomorphism `σ : R →+* R` (for example the Frobenius
endomorphism `frobenius R p` in characteristic `p`), and let `M` be a finite projective `R`-module
with pullback `fr : M →ₛₗ[σ] M'` along `σ`: the linearization `R ⊗[R, σ] M → M'` of `fr` is an
isomorphism (`LinearMap.IsSemilinearBaseChange`). A **`σ`-zip** (an `F`-zip when
`σ = frobenius R p`) consists of:

* a descending filtration `C : ℤ → Submodule R M'` of the pullback,
* an ascending filtration `D : ℤ → Submodule R M`,
* `R`-linear graded isomorphisms
  `φ i : (C i).Subquotient (C (i + 1)) ≃ₗ[R] TauCeti.GradedPiece D i`,

where both filtrations are finite, exhaustive and separated, by direct summands. A morphism of
`σ`-zips is a linear map `f : M₁ → M₂` preserving `D` whose pullback `M₁' → M₂'` preserves `C`, such
that the induced graded maps commute with the `φ i`.

A `σ`-zip is **ordinary** if `IsCompl (Submodule.span R (fr '' D (i - 1))) (C i)` for every
`i : ℤ`. When `σ` is a ring automorphism and `fr` is a `σ`-semilinear equivalence (for instance
over a perfect field of characteristic `p`), transporting submodules along `fr` preserves and
reflects `IsCompl`: if `C i = (F i).map fr` for a filtration `F : ℤ → Submodule R M` of `M`, then
ordinarity holds if and only if `IsCompl (D (i - 1)) (F i)` for every `i : ℤ`
(`TauCeti.FZip.isOrdinary_iff_isCompl_of_semilinearEquiv`, Wedhorn, Definition 1.12).

## Main definitions

* `TauCeti.FZip`: a `σ`-zip `(C, D, φ)` on `(M, M', fr)`.
* `TauCeti.FZip.Hom`: morphisms of `σ`-zips, with identity and composition. The map on pullbacks is
  the base change `TauCeti.FZip.Hom.pullbackMap` of the underlying linear map, not extra data.
* `TauCeti.FZip.IsOrdinary`: ordinarity `∀ i, IsCompl (Submodule.span R (fr '' D (i - 1))) (C i)`.

## Main results

* `TauCeti.FZip.isOrdinary_iff`: characterization of ordinarity.
* `TauCeti.FZip.isOrdinary_iff_isCompl_of_semilinearEquiv`: over a semilinear equivalence `e`
  (such as Frobenius pullback over a perfect field), if `C i = (F i).map e` for a filtration
  `F : ℤ → Submodule R M`, then ordinarity is equivalent to `∀ i, IsCompl (D (i - 1)) (F i)`.

## References

* T. Wedhorn, *De Rham cohomology of varieties over fields of positive characteristic*,
  NATO Sci. Peace Secur. Ser. D **16**, IOS Press, 2008, Definitions 1.7, 1.12, and 1.13.
-/

public section

namespace TauCeti

section FZipDef

variable {R : Type*} [CommRing R] {σ : R →+* R}
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- A linear-algebraic `F`-zip (more generally, a `σ`-zip) on a finite projective `R`-module `M`
with pullback `fr : M →ₛₗ[σ] M'` along `σ` (Wedhorn, Definitions 1.7 and 1.13): a descending
filtration `C` on `M'` and an ascending filtration `D` on `M`, both finite, exhaustive and separated
by direct summands, and `R`-linear graded isomorphisms
`φ i : (C i).Subquotient (C (i + 1)) ≃ₗ[R] GradedPiece D i`. -/
structure FZip [Module.Finite R M] [Module.Projective R M] (fr : M →ₛₗ[σ] M') where
  /-- `fr` exhibits `M'` as the pullback of `M` along `σ`. -/
  isSemilinearBaseChange : fr.IsSemilinearBaseChange
  /-- Descending filtration on the pullback module `M'`. -/
  C : ℤ → Submodule R M'
  /-- Antitonicity of `C`. -/
  antitone_C : Antitone C
  /-- `C` is exhaustive and bounded below. -/
  exists_C_eq_top : ∃ i, C i = ⊤
  /-- `C` is separated and bounded above. -/
  exists_C_eq_bot : ∃ i, C i = ⊥
  /-- The steps of `C` are direct summands. -/
  isComplemented_C : ∀ i, IsComplemented (C i)
  /-- Ascending filtration on `M`. -/
  D : ℤ → Submodule R M
  /-- Monotonicity of `D`. -/
  monotone_D : Monotone D
  /-- `D` is exhaustive and bounded above. -/
  exists_D_eq_top : ∃ i, D i = ⊤
  /-- `D` is separated and bounded below. -/
  exists_D_eq_bot : ∃ i, D i = ⊥
  /-- The steps of `D` are direct summands. -/
  isComplemented_D : ∀ i, IsComplemented (D i)
  /-- Graded `R`-linear isomorphisms `gr^i_C ≃ gr_i^D`. -/
  φ : ∀ i : ℤ, (C i).Subquotient (C (i + 1)) ≃ₗ[R] GradedPiece D i

namespace FZip

/-- An `F`-zip is **ordinary** if the pullback of `D (i - 1)` and `C i` are complementary submodules
of `M'` for every `i : ℤ`. -/
def IsOrdinary [Module.Finite R M] [Module.Projective R M] {fr : M →ₛₗ[σ] M'} (Z : FZip fr) :
    Prop :=
  ∀ i : ℤ, IsCompl (Submodule.span R (fr '' (Z.D (i - 1) : Set M))) (Z.C i)

theorem isOrdinary_iff [Module.Finite R M] [Module.Projective R M] {fr : M →ₛₗ[σ] M'}
    (Z : FZip fr) :
    Z.IsOrdinary ↔ ∀ i : ℤ, IsCompl (Submodule.span R (fr '' (Z.D (i - 1) : Set M))) (Z.C i) :=
  Iff.rfl

section Hom

variable {M₁ M₁' M₂ M₂' M₃ M₃' M₄ M₄' : Type*}
  [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [Module.Projective R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂] [Module.Projective R M₂]
  [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃] [Module.Projective R M₃]
  [AddCommGroup M₄] [Module R M₄] [Module.Finite R M₄] [Module.Projective R M₄]
  [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
  [AddCommGroup M₃'] [Module R M₃'] [AddCommGroup M₄'] [Module R M₄']
  {fr₁ : M₁ →ₛₗ[σ] M₁'} {fr₂ : M₂ →ₛₗ[σ] M₂'} {fr₃ : M₃ →ₛₗ[σ] M₃'} {fr₄ : M₄ →ₛₗ[σ] M₄'}
  {Z₁ : FZip fr₁} {Z₂ : FZip fr₂} {Z₃ : FZip fr₃} {Z₄ : FZip fr₄}

/-- A morphism of `σ`-zips from `Z₁` to `Z₂`: an `R`-linear map `f : M₁ →ₗ[R] M₂` that preserves
`D`, whose pullback `M₁' →ₗ[R] M₂'` preserves `C`, and whose induced graded maps commute with the
graded isomorphisms `φ`. -/
@[ext]
structure Hom (Z₁ : FZip fr₁) (Z₂ : FZip fr₂) where
  /-- Underlying `R`-linear map on `M`. -/
  toLinearMap : M₁ →ₗ[R] M₂
  /-- Preservation of the ascending filtration `D`. -/
  map_D_le : ∀ i, (Z₁.D i).map toLinearMap ≤ Z₂.D i
  /-- Preservation of the descending filtration `C` by the pullback of the underlying map. -/
  map_C_le : ∀ i, (Z₁.C i).map (Z₁.isSemilinearBaseChange.map fr₂ toLinearMap) ≤ Z₂.C i
  /-- Compatibility with the graded isomorphisms `φ`. -/
  comm_φ : ∀ i,
    (GradedPiece.map toLinearMap (fun j ↦ Submodule.map_le_iff_le_comap.mp (map_D_le j)) i).comp
        (Z₁.φ i).toLinearMap =
      (Z₂.φ i).toLinearMap.comp
        (Submodule.Subquotient.map (Z₁.isSemilinearBaseChange.map fr₂ toLinearMap)
          (Submodule.map_le_iff_le_comap.mp (map_C_le i))
          (Submodule.map_le_iff_le_comap.mp (map_C_le (i + 1))))

namespace Hom

/-- The map on pullbacks underlying a morphism of `σ`-zips: the base change along `σ` of the
underlying linear map. -/
noncomputable def pullbackMap (f : Hom Z₁ Z₂) : M₁' →ₗ[R] M₂' :=
  Z₁.isSemilinearBaseChange.map fr₂ f.toLinearMap

/-- Characterization of `pullbackMap` as the semilinear base change of `f.toLinearMap`. -/
theorem pullbackMap_def (f : Hom Z₁ Z₂) :
    f.pullbackMap = Z₁.isSemilinearBaseChange.map fr₂ f.toLinearMap := by
  rfl

@[simp]
theorem pullbackMap_apply (f : Hom Z₁ Z₂) (m : M₁) :
    f.pullbackMap (fr₁ m) = fr₂ (f.toLinearMap m) :=
  Z₁.isSemilinearBaseChange.map_apply fr₂ f.toLinearMap m

/-- The pullback map of a morphism of `σ`-zips preserves the descending filtration `C`. -/
theorem map_pullbackMap_C_le (f : Hom Z₁ Z₂) (i : ℤ) :
    (Z₁.C i).map f.pullbackMap ≤ Z₂.C i :=
  f.map_C_le i

/-- Graded compatibility of a morphism of `σ`-zips stated in terms of `pullbackMap`. -/
theorem comm_φ_pullbackMap (f : Hom Z₁ Z₂) (i : ℤ) :
    (GradedPiece.map f.toLinearMap
        (fun j ↦ Submodule.map_le_iff_le_comap.mp (f.map_D_le j)) i).comp (Z₁.φ i).toLinearMap =
      (Z₂.φ i).toLinearMap.comp
        (Submodule.Subquotient.map f.pullbackMap
          (Submodule.map_le_iff_le_comap.mp (f.map_pullbackMap_C_le i))
          (Submodule.map_le_iff_le_comap.mp (f.map_pullbackMap_C_le (i + 1)))) :=
  f.comm_φ i

/-- Identity morphism of a `σ`-zip. -/
def id (Z : FZip fr₁) : Hom Z Z where
  toLinearMap := LinearMap.id
  map_D_le _ := by simp
  map_C_le _ := by simp
  comm_φ i := by
    have hC : Submodule.Subquotient.map
        (Z.isSemilinearBaseChange.map fr₁ LinearMap.id)
        (Submodule.map_le_iff_le_comap.mp (by simp))
        (Submodule.map_le_iff_le_comap.mp (by simp)) =
        (LinearMap.id : (Z.C i).Subquotient (Z.C (i + 1)) →ₗ[R] _) := by
      ext x
      simp
    rw [GradedPiece.map_id, hC, LinearMap.id_comp, LinearMap.comp_id]

@[simp]
theorem id_toLinearMap (Z : FZip fr₁) : (id Z).toLinearMap = LinearMap.id := by
  rfl

/-- Composition of morphisms of `σ`-zips. -/
def comp (g : Hom Z₂ Z₃) (f : Hom Z₁ Z₂) : Hom Z₁ Z₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_D_le i := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_D_le i)).trans (g.map_D_le i)
  map_C_le i := by
    rw [Z₁.isSemilinearBaseChange.map_comp Z₂.isSemilinearBaseChange, Submodule.map_comp]
    exact (Submodule.map_mono (f.map_C_le i)).trans (g.map_C_le i)
  comm_φ i := by
    have hD := GradedPiece.map_comp f.toLinearMap
      (fun j ↦ Submodule.map_le_iff_le_comap.mp (f.map_D_le j))
      g.toLinearMap (fun j ↦ Submodule.map_le_iff_le_comap.mp (g.map_D_le j)) (p := i)
    have hC : Submodule.Subquotient.map
        (Z₁.isSemilinearBaseChange.map fr₃ (g.toLinearMap.comp f.toLinearMap))
        (Submodule.map_le_iff_le_comap.mp (by
          rw [Z₁.isSemilinearBaseChange.map_comp Z₂.isSemilinearBaseChange, Submodule.map_comp]
          exact (Submodule.map_mono (f.map_C_le i)).trans (g.map_C_le i)))
        (Submodule.map_le_iff_le_comap.mp (by
          rw [Z₁.isSemilinearBaseChange.map_comp Z₂.isSemilinearBaseChange, Submodule.map_comp]
          exact (Submodule.map_mono (f.map_C_le (i + 1))).trans (g.map_C_le (i + 1)))) =
        (Submodule.Subquotient.map (Z₂.isSemilinearBaseChange.map fr₃ g.toLinearMap)
          (Submodule.map_le_iff_le_comap.mp (g.map_C_le i))
          (Submodule.map_le_iff_le_comap.mp (g.map_C_le (i + 1)))).comp
          (Submodule.Subquotient.map (Z₁.isSemilinearBaseChange.map fr₂ f.toLinearMap)
            (Submodule.map_le_iff_le_comap.mp (f.map_C_le i))
            (Submodule.map_le_iff_le_comap.mp (f.map_C_le (i + 1)))) := by
      ext x
      simp [Z₁.isSemilinearBaseChange.map_comp Z₂.isSemilinearBaseChange]
    rw [hD, hC, LinearMap.comp_assoc, f.comm_φ, ← LinearMap.comp_assoc, g.comm_φ,
      LinearMap.comp_assoc]

@[simp]
theorem comp_toLinearMap (g : Hom Z₂ Z₃) (f : Hom Z₁ Z₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  rfl

@[simp]
theorem pullbackMap_id (Z : FZip fr₁) : (id Z).pullbackMap = LinearMap.id :=
  Z.isSemilinearBaseChange.map_id

@[simp]
theorem pullbackMap_comp (g : Hom Z₂ Z₃) (f : Hom Z₁ Z₂) :
    (g.comp f).pullbackMap = g.pullbackMap.comp f.pullbackMap :=
  Z₁.isSemilinearBaseChange.map_comp Z₂.isSemilinearBaseChange fr₃ g.toLinearMap f.toLinearMap

@[simp]
theorem id_comp (f : Hom Z₁ Z₂) : (id Z₂).comp f = f :=
  Hom.ext (LinearMap.id_comp _)

@[simp]
theorem comp_id (f : Hom Z₁ Z₂) : f.comp (id Z₁) = f :=
  Hom.ext (LinearMap.comp_id _)

theorem comp_assoc (h : Hom Z₃ Z₄) (g : Hom Z₂ Z₃) (f : Hom Z₁ Z₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (LinearMap.comp_assoc _ _ _)

end Hom

end Hom

end FZip

end FZipDef

section SemilinearEquiv

variable {R : Type*} [CommRing R] {σ σ' : R →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- **Opposite-flag transversality over a semilinear equivalence** (Wedhorn, Definition 1.12).
For a `σ`-zip `Z` along a semilinear equivalence `e : M ≃ₛₗ[σ] M'` whose descending filtration `C`
is the transport `F i ↦ (F i).map e` of a filtration `F` on `M` (as happens for Frobenius pullback
over a perfect field), `Z` is ordinary if and only if `D (i - 1)` and `F i` are complementary in
`M` for every `i : ℤ`. -/
theorem FZip.isOrdinary_iff_isCompl_of_semilinearEquiv [Module.Finite R M] [Module.Projective R M]
    (e : M ≃ₛₗ[σ] M') (Z : FZip e.toLinearMap) (F : ℤ → Submodule R M)
    (hC : ∀ i, Z.C i = (F i).map e.toLinearMap) :
    Z.IsOrdinary ↔ ∀ i : ℤ, IsCompl (Z.D (i - 1)) (F i) := by
  rw [FZip.isOrdinary_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Submodule.map_coe, Submodule.span_eq, hC i]
  exact (Submodule.orderIsoMapComap e).isCompl_iff.symm

end SemilinearEquiv

end TauCeti
