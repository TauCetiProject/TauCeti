/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Separable
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.RingTheory.Unramified.Field

/-!
# Self-pullbacks of finite separable field extensions

The self-pullback of the spectrum of a finite separable extension decomposes into a finite
coproduct of field spectra, by the Artinian decomposition of its tensor product algebra.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

/-- The self-overlap of the spectrum of a finite separable extension is a finite coproduct
of spectra of fields. -/
theorem exists_iso_coproduct_fields_pullback (k K : Type u) [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, Field (L i)),
      Nonempty ((∐ fun i ↦ Spec (CommRingCat.of (L i))) ≅ pullback f f) := by
  let A := K ⊗[k] K
  let _ : _root_.Algebra.FormallyUnramified k K :=
    _root_.Algebra.FormallyUnramified.of_isSeparable k K
  let ι := MaximalSpectrum A
  let L (i : ι) := A ⧸ i.asIdeal
  let _ (i : ι) : i.asIdeal.IsMaximal := i.isMaximal
  let _ (i : ι) : Field (L i) := Ideal.Quotient.field i.asIdeal
  let R (i : ι) := CommRingCat.of (L i)
  let e := (IsArtinianRing.equivPi A).toRingEquiv.toCommRingCatIso
  exact ⟨ι, inferInstance, L, inferInstance, ⟨
    asIso (sigmaSpec R) ≪≫ Scheme.Spec.mapIso e.op ≪≫ (pullbackSpecIso k K K).symm⟩⟩

end TauCeti.AlgebraicGeometry
