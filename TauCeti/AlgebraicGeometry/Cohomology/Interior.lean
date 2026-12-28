/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
public import TauCeti.LinearAlgebra.Submodule.CompatibleMaps
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Id
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Interior coherent cohomology

Let `X` be a scheme over a commutative ring `R`, with boundary cut out by an
ideal sheaf `I`. For a sheaf of modules `E`, the interior cohomology is the
`R`-submodule of `Hⁿ(X, E)` consisting of classes lifting to `Hⁿ(X, E ⊗ I)`.
For a canonical extension of an automorphic vector bundle, these are precisely
the classes admitting a subcanonical lift.

* `mem_interiorCohomology_iff_cohomologyPullback_eq_zero` tests membership by
  restriction to the boundary when `E ⊗ I ⟶ E` is monic, in particular for vector bundles.
* `mem_compatibleMaps_interiorCohomology_of_comp_eq` lets an operator respecting
  the boundary ideal map act on interior cohomology via `Submodule.restrictLinear`.
* Pullbacks preserve the image if the inverse image ideal is contained in the
  new boundary ideal. This allows a nonreduced inverse image at ramified levels.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular
  symplectic representations*, §5.3.
* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular
  weights*, §15.2.3.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y Z : Scheme.{u}} (I : X.IdealSheafData) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
  (E : X.Modules) (n : ℕ)

/-- Interior cohomology with boundary ideal `I`, as a submodule of the cohomology of `E`. -/
def interiorCohomology : Submodule R (Cohomology E n) :=
  LinearMap.range (cohomologyMapBaseLinear R X (I.tensorSheafι E) n)

/-- The image defining interior cohomology uses the base-linear boundary ideal map. -/
theorem interiorCohomology_def :
    I.interiorCohomology R E n =
      LinearMap.range (cohomologyMapBaseLinear R X (I.tensorSheafι E) n) :=
  (rfl)

/-- A class is interior precisely when it has a lift through the ideal twist. -/
theorem mem_interiorCohomology_iff (x : Cohomology E n) :
    x ∈ I.interiorCohomology R E n ↔
      ∃ y, cohomologyMapBaseLinear R X (I.tensorSheafι E) n y = x := by
  rw [interiorCohomology_def, LinearMap.mem_range]

/-- In degree zero an interior class is a section admitting a lift to `E ⊗ I`. -/
theorem mem_interiorCohomology_zero_iff (x : Cohomology E 0) :
    x ∈ I.interiorCohomology R E 0 ↔
      ∃ s, (I.tensorSheafι E).app ⊤ s = cohomologyZeroBaseLinearEquiv R X E x := by
  rw [mem_interiorCohomology_iff,
    (cohomologyZeroBaseLinearEquiv R X (E ⊗ I.sheaf)).surjective.exists]
  simp only [← cohomologyZeroBaseLinearEquiv_naturality, EmbeddingLike.apply_eq_iff_eq]

/-- For empty boundary every class is interior. -/
@[simp]
theorem interiorCohomology_top :
    (⊤ : X.IdealSheafData).interiorCohomology R E n = ⊤ := by
  have : IsIso (⊤ : X.IdealSheafData).sheafιUnit := by
    rw [sheafιUnit_def]
    infer_instance
  have : IsIso ((⊤ : X.IdealSheafData).tensorSheafι E) := by
    rw [tensorSheafι_eq_whiskerLeft_sheafιUnit]
    infer_instance
  rw [interiorCohomology_def, LinearMap.range_eq_top, coe_cohomologyMapBaseLinear,
    cohomologyMap_eq]
  exact (CategoryTheory.Sheaf.H.map_bijective_of_isIso _ n).surjective

/-- Interior cohomology vanishes exactly when the map from the ideal twist vanishes. -/
@[simp]
theorem interiorCohomology_eq_bot_iff :
    I.interiorCohomology R E n = ⊥ ↔ cohomologyMapBaseLinear R X (I.tensorSheafι E) n = 0 := by
  rw [interiorCohomology_def, LinearMap.range_eq_bot]

/-- Enlarging the boundary ideal weakens the lifting condition. -/
theorem interiorCohomology_mono {J : X.IdealSheafData} (h : I ≤ J) :
    I.interiorCohomology R E n ≤ J.interiorCohomology R E n := by
  have eq : E ◁ I.sheafHomOfLE h ≫ J.tensorSheafι E = I.tensorSheafι E := by
    have e : I.sheafHomOfLE h ≫ J.sheafιUnit = I.sheafιUnit := by
      rw [sheafιUnit_def, sheafιUnit_def]
      exact I.sheafHomOfLE_sheafι h
    rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, tensorSheafι_eq_whiskerLeft_sheafιUnit,
      ← MonoidalCategory.whiskerLeft_comp_assoc, e]
  rw [interiorCohomology_def, interiorCohomology_def, ← eq, cohomologyMapBaseLinear_comp]
  exact LinearMap.range_comp_le_range _ _

section Boundary

variable [Mono (I.tensorSheafι E)]

/-- An interior class is exactly a class whose restriction to the boundary vanishes. -/
theorem mem_interiorCohomology_iff_cohomologyPullback_eq_zero (x : Cohomology E n) :
    x ∈ I.interiorCohomology R E n ↔ I.subschemeι.cohomologyPullback E n x = 0 := by
  have : Mono (I.subschemeι.ker.tensorSheafι E) := by rw [ker_subschemeι]; infer_instance
  have h := I.subschemeι.exact_cohomologyMap_tensorSheafι_cohomologyPullback E n
  rw [ker_subschemeι] at h
  simp only [mem_interiorCohomology_iff, coe_cohomologyMapBaseLinear]
  exact (h x).symm

/-- Interior cohomology is the kernel of base-linear restriction to the boundary. -/
theorem interiorCohomology_eq_ker [I.subscheme.Over (Spec (.of R))]
    [I.subschemeι.IsOver (Spec (.of R))] :
    I.interiorCohomology R E n =
      LinearMap.ker (I.subschemeι.cohomologyPullbackBaseLinear R E n) := by
  ext x
  rw [mem_interiorCohomology_iff_cohomologyPullback_eq_zero, LinearMap.mem_ker,
    Hom.cohomologyPullbackBaseLinear_apply]

end Boundary

section Operators

variable {I R E n} {J : Y.IdealSheafData} {F : Y.Modules} {m : ℕ}

/-- An operator on ambient cohomology that fits into a square with the two ideal
twists acts on interior cohomology. Restrict it by `Submodule.restrictLinear`. -/
theorem mem_compatibleMaps_interiorCohomology_of_comp_eq
    {f : Cohomology E n →ₗ[R] Cohomology F m}
    {g : Cohomology (E ⊗ I.sheaf) n →ₗ[R] Cohomology (F ⊗ J.sheaf) m}
    (h : f ∘ₗ cohomologyMapBaseLinear R X (I.tensorSheafι E) n =
      cohomologyMapBaseLinear R Y (J.tensorSheafι F) m ∘ₗ g) :
    f ∈ (I.interiorCohomology R E n).compatibleMaps (J.interiorCohomology R F m) := by
  rw [Submodule.mem_compatibleMaps, interiorCohomology_def, interiorCohomology_def]
  exact LinearMap.range_le_comap_range_of_comp_eq h

end Operators

variable {E} {E' E'' : X.Modules}

/-- Coefficient morphisms carry interior classes to interior classes. -/
theorem cohomologyMapBaseLinear_mem_compatibleMaps_interiorCohomology (φ : E ⟶ E') :
    cohomologyMapBaseLinear R X φ n ∈
      (I.interiorCohomology R E n).compatibleMaps (I.interiorCohomology R E' n) := by
  apply mem_compatibleMaps_interiorCohomology_of_comp_eq
    (g := cohomologyMapBaseLinear R X (φ ▷ I.sheaf) n)
  rw [← cohomologyMapBaseLinear_comp, ← cohomologyMapBaseLinear_comp, tensorSheafι_naturality]

/-- The map on interior cohomology induced by a coefficient morphism. -/
def interiorCohomologyMap (φ : E ⟶ E') :
    I.interiorCohomology R E n →ₗ[R] I.interiorCohomology R E' n :=
  Submodule.restrictLinear _ _
    ⟨_, I.cohomologyMapBaseLinear_mem_compatibleMaps_interiorCohomology R n φ⟩

/-- Inclusion in ambient cohomology intertwines the coefficient maps. -/
@[simp]
theorem coe_interiorCohomologyMap_apply (φ : E ⟶ E') (x : I.interiorCohomology R E n) :
    (I.interiorCohomologyMap R n φ x : Cohomology E' n) = cohomologyMapBaseLinear R X φ n x := by
  rw [interiorCohomologyMap, Submodule.coe_restrictLinear_apply]

/-- The identity coefficient map acts as the identity. -/
@[simp]
theorem interiorCohomologyMap_id (E : X.Modules) :
    I.interiorCohomologyMap R n (𝟙 E) = LinearMap.id := by
  ext
  simp

/-- Composing coefficient maps composes their actions on the interior image. -/
@[simp]
theorem interiorCohomologyMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    I.interiorCohomologyMap R n (φ ≫ ψ) =
      I.interiorCohomologyMap R n ψ ∘ₗ I.interiorCohomologyMap R n φ := by
  ext
  simp only [coe_interiorCohomologyMap_apply, cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

/-- The action on interior cohomology is additive in the coefficient map. -/
@[simp]
theorem interiorCohomologyMap_add (φ ψ : E ⟶ E') :
    I.interiorCohomologyMap R n (φ + ψ) =
      I.interiorCohomologyMap R n φ + I.interiorCohomologyMap R n ψ := by
  ext
  simp

/-- The zero coefficient map acts by zero. -/
@[simp]
theorem interiorCohomologyMap_zero (E E' : X.Modules) :
    I.interiorCohomologyMap R n (0 : E ⟶ E') = 0 := by
  ext
  simp

/-- Multiplication by a base scalar on the coefficient acts by that scalar on the
interior image. -/
@[simp↓]
theorem interiorCohomologyMap_globalSectionsSmul_base (E : X.Modules) (r : R) :
    I.interiorCohomologyMap R n (E.globalSectionsSmul (baseRingToGlobalSections R X r)) =
      r • LinearMap.id := by
  ext x
  rw [coe_interiorCohomologyMap_apply, cohomologyMapBaseLinear_globalSectionsSmul_base]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul]

section Pullback

variable (E) {J : Y.IdealSheafData} (f : Y ⟶ X) [f.IsOver (Spec (.of R))]

/-- Pullback preserves the interior image for any boundary whose ideal contains
the inverse image ideal. No flatness of the level map is required. -/
theorem cohomologyPullbackBaseLinear_mem_compatibleMaps_interiorCohomology
    (h : I.comap f ≤ J) :
    f.cohomologyPullbackBaseLinear R E n ∈ (I.interiorCohomology R E n).compatibleMaps
      (J.interiorCohomology R ((Modules.pullback f).obj E) n) := by
  let F := Modules.pullback f
  let φ := Functor.OplaxMonoidal.δ F E I.sheaf ≫ F.obj E ◁ I.pullbackSheafHom f
  have hφ : φ ≫ (I.comap f).tensorSheafι (F.obj E) = F.map (I.tensorSheafι E) := by
    dsimp only [φ, F]
    rw [Category.assoc, ← μ_pullback_map_tensorSheafι, Functor.Monoidal.δ_μ_assoc]
  rw [Submodule.mem_compatibleMaps]
  refine le_trans ?_ (Submodule.comap_mono ((I.comap f).interiorCohomology_mono R _ n h))
  apply (Submodule.mem_compatibleMaps _ _).mp
  apply mem_compatibleMaps_interiorCohomology_of_comp_eq
    (g := cohomologyMapBaseLinear R Y φ n ∘ₗ f.cohomologyPullbackBaseLinear R (E ⊗ I.sheaf) n)
  rw [← LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, hφ]
  ext x
  dsimp only [F, LinearMap.comp_apply]
  rw [f.cohomologyPullbackBaseLinear_apply, f.cohomologyPullbackBaseLinear_apply,
    coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear, Hom.cohomologyPullback_cohomologyMap]

/-- Level pullback on interior cohomology, with the target boundary specified by `h`. -/
def interiorCohomologyPullback (h : I.comap f ≤ J) :
    I.interiorCohomology R E n →ₗ[R] J.interiorCohomology R ((Modules.pullback f).obj E) n :=
  Submodule.restrictLinear _ _
    ⟨_, I.cohomologyPullbackBaseLinear_mem_compatibleMaps_interiorCohomology R E n f h⟩

/-- The image of a pulled-back interior class is the usual cohomological pullback. -/
@[simp]
theorem coe_interiorCohomologyPullback_apply (h : I.comap f ≤ J)
    (x : I.interiorCohomology R E n) :
    (I.interiorCohomologyPullback R E n f h x : Cohomology _ n) = f.cohomologyPullback E n x := by
  rw [interiorCohomologyPullback, Submodule.coe_restrictLinear_apply]
  exact f.cohomologyPullbackBaseLinear_apply R E n x

/-- Pullback along the identity is the canonical identification. -/
@[simp]
theorem interiorCohomologyPullback_id :
    I.interiorCohomologyPullback R E n (𝟙 X) (I.comap_id.le) =
      I.interiorCohomologyMap R n ((Modules.pullbackId X).inv.app E) := by
  ext x
  rw [coe_interiorCohomologyPullback_apply, coe_interiorCohomologyMap_apply,
    coe_cohomologyMapBaseLinear, Hom.cohomologyPullback_id_apply]

/-- Consecutive level changes agree with pullback along their composite after
identifying the two pullbacks of the coefficient. -/
theorem interiorCohomologyPullback_comp {K : Z.IdealSheafData}
    (h : I.comap f ≤ J) (g : Z ⟶ Y) [g.IsOver (Spec (.of R))] (k : J.comap g ≤ K) :
    I.interiorCohomologyPullback R E n (g ≫ f)
      (by rw [comap_comp]; exact (comap_mono g h).trans k) =
    K.interiorCohomologyMap R n ((Modules.pullbackComp g f).hom.app E) ∘ₗ
      J.interiorCohomologyPullback R _ n g k ∘ₗ I.interiorCohomologyPullback R E n f h := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_interiorCohomologyPullback_apply,
    coe_interiorCohomologyMap_apply, coe_cohomologyMapBaseLinear]
  dsimp only [Functor.comp_obj]
  rw [J.coe_interiorCohomologyPullback_apply, I.coe_interiorCohomologyPullback_apply,
    Hom.cohomologyPullback_comp_apply]

variable {E} in
/-- Level pullback is natural in the coefficient sheaf. -/
theorem interiorCohomologyPullback_comp_map (h : I.comap f ≤ J) (φ : E ⟶ E') :
    I.interiorCohomologyPullback R E' n f h ∘ₗ I.interiorCohomologyMap R n φ =
      J.interiorCohomologyMap R n ((Modules.pullback f).map φ) ∘ₗ
        I.interiorCohomologyPullback R E n f h := by
  ext x
  simp only [LinearMap.comp_apply, coe_interiorCohomologyMap_apply,
    coe_interiorCohomologyPullback_apply, coe_cohomologyMapBaseLinear,
    Hom.cohomologyPullback_cohomologyMap]

end Pullback

end AlgebraicGeometry.Scheme.IdealSheafData
