/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Relative.Exact
public import TauCeti.CategoryTheory.Exact.Resolution.Unbounded.OfChainComplex
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Relatively projective resolutions of modules

Let `f : A →+* B` be a ring homomorphism. A resolution of a `B`-module by relatively projective
modules, in the sense of Hochschild's relative homological algebra, is a projective resolution for
the relative exact structure `f.relativeExactStructure`: its syzygy sequences split over `A`.

This file gives the two facts which produce such resolutions. The modules `S ⊗[R] V` extended from
the base ring of an algebra are relatively projective, with no hypothesis on the `R`-module `V`.
A chain complex of relatively projective modules with an `A`-linear contracting homotopy in
positive degrees is a relatively projective resolution. Both apply to the bar complex of an
algebra which need not be projective, or even flat, over its base ring.

## Main definitions

* `RingHom.relativeProjectiveResolution`: the relatively projective resolution given by a chain
  complex with an `A`-linear contraction.

* `RingHom.relativeProjectiveResolutionComplexIso`, `RingHom.relativeProjectiveResolutionZIso`: its
  complex and the module it resolves.

## Main results

* `ModuleCat.isProjective_relativeExactStructure_tensorProduct`: the module `S ⊗[R] V` is
  projective relative to `R`.

## References

* G. Hochschild, *Relative homological algebra*, Transactions of the American Mathematical
  Society **82** (1956), 246--269.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped TensorProduct

universe v u₁ u₂

/-- A module `S ⊗[R] V` extended from the base ring of the `R`-algebra `S` is projective relative
to `R`. -/
theorem ModuleCat.isProjective_relativeExactStructure_tensorProduct (R : Type u₁) (S : Type u₂)
    [CommRing R] [Ring S] [Algebra R S] (V : Type v) [AddCommGroup V] [Module R V] :
    (algebraMap R S).relativeExactStructure.isProjective
      (ModuleCat.of.{max v u₂} S (S ⊗[R] V)) := by
  refine ExactStructure.isProjective_iff.mpr fun X Y p hp g ↦ ?_
  obtain ⟨⟨σ, hσ⟩⟩ := (RingHom.relativeExactStructure_isDeflation_iff _ p).mp hp
  let : Module R X := Module.compHom X (algebraMap R S)
  have : IsScalarTower R S X := .of_algebraMap_smul fun _ _ ↦ rfl
  -- The `R`-linear map `v ↦ σ (g (1 ⊗ v))`, whose `S`-linear extension lifts `g`.
  let l : V →ₗ[R] X :=
    { toFun v := σ.hom (g.hom (1 ⊗ₜ v))
      map_add' v w := by
        rw [TensorProduct.tmul_add, map_add]
        exact map_add σ.hom _ _
      map_smul' r v := by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[R] v), map_smul]
        exact map_smul σ.hom r _ }
  refine ⟨ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton S (V →ₗ[R] X) l)), ModuleCat.hom_ext ?_⟩
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    have h : p.hom (l v) = g.hom (1 ⊗ₜ v) := congr(ModuleCat.Hom.hom $hσ (g.hom (1 ⊗ₜ v)))
    calc p.hom (s • l v) = s • p.hom (l v) := map_smul p.hom s (l v)
      _ = g.hom (s ⊗ₜ v) := by rw [h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace RingHom

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] (f : A →+* B)
  (K : ChainComplex (ModuleCat.{v} B) ℕ)

/-- For a chain complex of `B`-modules with an `A`-linear contraction in positive degrees, the
sequences `Kₙ₊₁ / im d ⟶ Kₙ ⟶ Kₙ / im d` are conflations of the relative exact structure. -/
theorem relativeExactStructure_conflation_fromOpcycles_pOpcycles
    (h : ∀ n, (ModuleCat.restrictScalars f).obj (K.X n) ⟶
      (ModuleCat.restrictScalars f).obj (K.X (n + 1)))
    (hh : ∀ n, (ModuleCat.restrictScalars f).map (K.d (n + 1) n) ≫ h n +
      h (n + 1) ≫ (ModuleCat.restrictScalars f).map (K.d (n + 2) (n + 1)) = 𝟙 _) (n : ℕ) :
    f.relativeExactStructure.Conflation
      (ShortComplex.mk (K.fromOpcycles (n + 1) n) (K.pOpcycles n)
        (K.fromOpcycles_pOpcycles (n + 1) n)) := by
  let F := ModuleCat.restrictScalars.{v} f
  -- The retraction is the contraction followed by the projection onto the opcycles.
  have hr : F.map (K.fromOpcycles (n + 1) n) ≫ h n ≫ F.map (K.pOpcycles (n + 1)) = 𝟙 _ := by
    rw [← cancel_epi (F.map (K.pOpcycles (n + 1))), ← F.map_comp_assoc, K.p_fromOpcycles,
      ← Category.assoc, eq_sub_of_add_eq (hh n), Preadditive.sub_comp, Category.assoc,
      ← F.map_comp, K.d_pOpcycles, F.map_zero, comp_zero, sub_zero, Category.id_comp,
      Category.comp_id]
  have hs : IsSplitMono (F.map (K.fromOpcycles (n + 1) n)) := ⟨⟨⟨_, hr⟩⟩⟩
  have : Mono (K.fromOpcycles (n + 1) n) := F.mono_of_mono_map inferInstance
  refine (relativeExactStructure_conflation_iff_shortExact_and_isSplitMono f _).mpr ⟨.mk ?_, hs⟩
  -- `Kₙ ⟶ Kₙ / im d` is the cokernel of `d`, which factors through `Kₙ₊₁ / im d`.
  refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (K.d (n + 1) n) (K.pOpcycles n) (K.d_pOpcycles _ _))
    (S₂ := ShortComplex.mk (K.fromOpcycles (n + 1) n) (K.pOpcycles n)
      (K.fromOpcycles_pOpcycles (n + 1) n))
    { τ₁ := K.pOpcycles (n + 1), τ₂ := 𝟙 _, τ₃ := 𝟙 _ }).1 ?_
  exact ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel (n + 1) n (by simp))

/-- **Relatively projective resolutions from contractions.** A chain complex `K` of `B`-modules
whose terms are projective relative to `f : A →+* B`, with `A`-linear maps `h` satisfying
`h d + d h = 1` in positive degrees, is a relatively projective resolution of `K₀ / im d`. -/
noncomputable def relativeProjectiveResolution
    (hK : ∀ n, f.relativeExactStructure.isProjective (K.X n))
    (h : ∀ n, (ModuleCat.restrictScalars f).obj (K.X n) ⟶
      (ModuleCat.restrictScalars f).obj (K.X (n + 1)))
    (hh : ∀ n, (ModuleCat.restrictScalars f).map (K.d (n + 1) n) ≫ h n +
      h (n + 1) ≫ (ModuleCat.restrictScalars f).map (K.d (n + 2) (n + 1)) = 𝟙 _) :
    f.relativeExactStructure.ProjectiveResolution :=
  .ofChainComplex K hK fun n ↦
    f.relativeExactStructure_conflation_fromOpcycles_pOpcycles K h hh n

variable {K} (hK : ∀ n, f.relativeExactStructure.isProjective (K.X n))
  (h : ∀ n, (ModuleCat.restrictScalars f).obj (K.X n) ⟶
    (ModuleCat.restrictScalars f).obj (K.X (n + 1)))
  (hh : ∀ n, (ModuleCat.restrictScalars f).map (K.d (n + 1) n) ≫ h n +
    h (n + 1) ≫ (ModuleCat.restrictScalars f).map (K.d (n + 2) (n + 1)) = 𝟙 _)

/-- The complex of the relatively projective resolution given by a complex `K` is `K`. -/
noncomputable def relativeProjectiveResolutionComplexIso :
    (f.relativeProjectiveResolution K hK h hh).complex ≅ K :=
  ExactStructure.ProjectiveResolution.ofChainComplexIso hK _

/-- The relatively projective resolution given by a complex `K` resolves `M`, for an augmentation
`K ⟶ M[0]` which is a quasi-isomorphism. -/
noncomputable def relativeProjectiveResolutionZIso {M : ModuleCat.{v} B}
    (π : K ⟶ (ChainComplex.single₀ _).obj M) [QuasiIso π] :
    (f.relativeProjectiveResolution K hK h hh).Z 0 ≅ M :=
  ExactStructure.ProjectiveResolution.ofChainComplexZIso hK _ π

/-- Under the identifications of the terms and of the resolved object, the first deflation of the
relatively projective resolution given by a complex is the augmentation in degree zero. -/
theorem π_zero_comp_relativeProjectiveResolutionZIso_hom {M : ModuleCat.{v} B}
    (π : K ⟶ (ChainComplex.single₀ _).obj M) [QuasiIso π] :
    (f.relativeProjectiveResolution K hK h hh).π 0 ≫
        (f.relativeProjectiveResolutionZIso hK h hh π).hom =
      (f.relativeProjectiveResolutionComplexIso hK h hh).hom.f 0 ≫ π.f 0 :=
  ExactStructure.ProjectiveResolution.π_zero_comp_ofChainComplexZIso_hom hK _ π

end RingHom
