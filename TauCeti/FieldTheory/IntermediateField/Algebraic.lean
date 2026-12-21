/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Finite intermediate fields under inverse images

The inverse image of a finite intermediate field under an algebra map is finite-dimensional.
This lets finite subextensions be transported between ambient extensions, for example when
comparing their Krull topologies.
-/

public section

namespace IntermediateField

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

/-- The preimage of a finite intermediate field `M` of `E/F` under an `F`-algebra map `g` into `E`
is finite over `F`: restricting `g` embeds it `F`-linearly into `M`. -/
instance finiteDimensional_comap (M : IntermediateField F E) [FiniteDimensional F M]
    (g : L →ₐ[F] E) : FiniteDimensional F (M.comap g) :=
  .of_injective ((g.comp (val _)).codRestrict M.toSubalgebra fun x ↦ x.property).toLinearMap
    (RingHom.injective _)

end IntermediateField

/-- An element transcendental over the source of a finite field extension cannot come from
the intermediate field. -/
theorem RingHom.Finite.notMem_range_of_transcendental_comp
    {K L M : Type*} [Field K] [Field L] [Field M]
    (φ : K →+* L) (ψ : L →+* M) (hfin : φ.Finite) {t : M}
    (htr : ∀ q : Polynomial K, q.eval₂ (ψ.comp φ) t = 0 → q = 0) :
    t ∉ Set.range ψ := by
  rintro ⟨u, hu⟩
  let := φ.toAlgebra; let := (ψ.comp φ).toAlgebra; let := ψ.toAlgebra
  have : Module.Finite K L := hfin
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (transcendental_iff.mpr htr)
    (hu ▸ (isAlgebraic_algebraMap_iff (RingHom.injective ψ)).mpr (IsAlgebraic.of_finite (R := K) u))
