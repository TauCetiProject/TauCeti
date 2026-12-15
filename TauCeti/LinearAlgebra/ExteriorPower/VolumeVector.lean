/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.Restrict

/-!
# The exterior vector of an invariant subspace

Take the exterior product of a basis of a subspace. It gives a nonzero
vector in the exterior power of the ambient space. Every endomorphism
that preserves the subspace acts on this vector by its restricted determinant.
In particular, every unipotent endomorphism that preserves the subspace
fixes this vector. This gives a test for membership in the stabilizer of
the vector in the exterior power.
-/

public section

open Module exteriorPower

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The image of the wedge of `Module.finBasis K D` in the exterior power of `V`.
A change of basis multiplies the vector by a nonzero scalar. This choice fixes
neither a volume normalization nor an orientation. -/
noncomputable def volumeVector (D : Submodule K V) [FiniteDimensional K D] : ⋀[K]^(finrank K D) V :=
  exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D))

/-- The vector is the image of the top wedge under the subspace inclusion. -/
theorem volumeVector_def (D : Submodule K V) [FiniteDimensional K D] :
    volumeVector D = exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D)) :=
  (rfl)

/-- The determinant of the basis change gives the factor for any other basis. -/
theorem map_ιMulti_basis {D : Submodule K V} [FiniteDimensional K D]
    (b : Basis (Fin (finrank K D)) K D) :
    exteriorPower.map _ D.subtype (ιMulti K _ b) =
      (Module.finBasis K D).det b • volumeVector D := by
  rw [volumeVector_def, (Module.finBasis K D).exteriorPower_ιMulti_eq_det_smul b, map_smul]

/-- A basis always gives a nonzero exterior product, including in dimension zero. -/
theorem volumeVector_ne_zero (D : Submodule K V) [FiniteDimensional K D] :
    volumeVector D ≠ 0 := by
  intro hz
  have hi := exteriorPower.map_injective_field (n := finrank K D) D.subtype_injective
  have h : ιMulti K _ (Module.finBasis K D) = 0 := hi (hz.trans (map_zero _).symm)
  exact (ιMulti_ne_zero_iff _).mpr (Module.finBasis K D).linearIndependent h

/-- The eigenvalue on the exterior vector is the determinant on the invariant subspace. -/
theorem map_volumeVector {D : Submodule K V} [FiniteDimensional K D] {F : Module.End K V}
    (hd : ∀ x ∈ D, F x ∈ D) :
    exteriorPower.map (finrank K D) F (volumeVector D) =
      LinearMap.det (F.restrict hd) • volumeVector D := by
  have he : F.comp D.subtype = D.subtype.comp (F.restrict hd) :=
    (LinearMap.subtype_comp_restrict hd).symm
  rw [volumeVector, ← LinearMap.comp_apply, ← exteriorPower.map_comp, he,
    exteriorPower.map_comp, LinearMap.comp_apply, LinearMap.map_exteriorPower_finrank_eq_det_smul,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul]

variable {D : Submodule K V} {F : Module.End K V}

/-- The exterior vector of every invariant subspace is fixed by a unipotent map. -/
theorem map_volumeVector_of_isNilpotent_sub_one [FiniteDimensional K D]
    (hd : ∀ x ∈ D, F x ∈ D)
    (hu : IsNilpotent (F - 1)) :
    exteriorPower.map (finrank K D) F (volumeVector D) = volumeVector D := by
  rw [map_volumeVector hd, LinearMap.det_eq_one_of_isNilpotent_sub_one
    (Module.End.isNilpotent_restrict_sub_one hd hu), one_smul]

end Submodule
