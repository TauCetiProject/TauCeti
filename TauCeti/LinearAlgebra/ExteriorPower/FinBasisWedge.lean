/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.Restrict

/-!
# The top wedge of a basis of an invariant subspace

Take the exterior product of a basis of a subspace. It gives a nonzero
vector in the exterior power of the ambient space. Every endomorphism
that preserves the subspace acts on this vector by its restricted determinant.
A semilinear map that preserves the subspace multiplies the vector by the
determinant of its matrix in the basis.
In particular, every unipotent endomorphism that preserves the subspace
fixes this vector.
-/

public section

open Module exteriorPower

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The image of the wedge of `Module.finBasis K D` in the exterior power of `V`.
A change of basis multiplies the vector by a nonzero scalar. -/
noncomputable def finBasisWedge (D : Submodule K V) [FiniteDimensional K D] :
    ⋀[K]^(finrank K D) V :=
  exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D))

/-- The vector is the image of the top wedge under the subspace inclusion. -/
theorem finBasisWedge_def (D : Submodule K V) [FiniteDimensional K D] :
    finBasisWedge D = exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D)) :=
  (rfl)

/-- The determinant of the basis change gives the factor for any other basis. -/
theorem exteriorPower_map_subtype_ιMulti_eq_det_smul_finBasisWedge
    {D : Submodule K V} [FiniteDimensional K D]
    (b : Basis (Fin (finrank K D)) K D) :
    exteriorPower.map _ D.subtype (ιMulti K _ b) =
      (Module.finBasis K D).det b • finBasisWedge D := by
  rw [finBasisWedge_def, (Module.finBasis K D).exteriorPower_ιMulti_eq_det_smul b, map_smul]

/-- A basis always gives a nonzero exterior product, including in dimension zero. -/
theorem finBasisWedge_ne_zero (D : Submodule K V) [FiniteDimensional K D] :
    finBasisWedge D ≠ 0 := by
  intro hz
  have hi := exteriorPower.map_injective_field (n := finrank K D) D.subtype_injective
  have h : ιMulti K _ (Module.finBasis K D) = 0 := hi (hz.trans (map_zero _).symm)
  exact (ιMulti_ne_zero_iff _).mpr (Module.finBasis K D).linearIndependent h

/-- A semilinear map that preserves the subspace multiplies the exterior vector by the determinant
of the images of the basis vectors. -/
theorem exteriorPower_semilinearMap_finBasisWedge {a : K →+* K} {D : Submodule K V}
    [FiniteDimensional K D] {F : V →ₛₗ[a] V} (hd : ∀ x ∈ D, F x ∈ D) :
    exteriorPower.semilinearMap (finrank K D) F (finBasisWedge D) =
      (Module.finBasis K D).det (F.restrict hd ∘ Module.finBasis K D) • finBasisWedge D := by
  have he : F ∘ D.subtype ∘ Module.finBasis K D =
      D.subtype ∘ F.restrict hd ∘ Module.finBasis K D := funext fun i ↦ by simp
  rw [finBasisWedge_def, ← map_smul, ← (Module.finBasis K D).exteriorPower_ιMulti_eq_det_smul]
  simp only [exteriorPower.map_apply_ιMulti, exteriorPower.semilinearMap_ιMulti, he]

/-- The eigenvalue on the exterior vector is the determinant on the invariant subspace. -/
theorem exteriorPower_map_finBasisWedge {D : Submodule K V} [FiniteDimensional K D]
    {F : Module.End K V} (hd : ∀ x ∈ D, F x ∈ D) :
    exteriorPower.map (finrank K D) F (finBasisWedge D) =
      LinearMap.det (F.restrict hd) • finBasisWedge D := by
  rw [← exteriorPower.semilinearMap_linearMap, exteriorPower_semilinearMap_finBasisWedge hd,
    Basis.det_comp, Basis.det_self, mul_one]

variable {D : Submodule K V} {F : Module.End K V}

/-- The exterior vector of every invariant subspace is fixed by a unipotent map. -/
theorem exteriorPower_map_finBasisWedge_of_isNilpotent_sub_one [FiniteDimensional K D]
    (hd : ∀ x ∈ D, F x ∈ D)
    (hu : IsNilpotent (F - 1)) :
    exteriorPower.map (finrank K D) F (finBasisWedge D) = finBasisWedge D := by
  have hn := Module.End.isNilpotent_restrict_sub_one hd hu
  rw [exteriorPower_map_finBasisWedge hd, LinearMap.det_eq_one_of_isNilpotent_sub_one hn, one_smul]

end Submodule
