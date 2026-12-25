/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Homology.Bifunctor.ObjectProperty
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Bounded
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-!
# Tensor products of strict complexes with formal support

Let `X` be a formal scheme. The tensor product `E ⊗ F` of a strict complex `E` with support in the
closed formal subscheme `Y = V(𝒥)` and a strict complex `F` with support in `Z = V(𝒦)` is a strict
complex with support in the intersection `Y ∩ Z = V(𝒥 ⊔ 𝒦)`
(`TauCeti.FormalScheme.IdealSheafData.strictComplexes_tensorObj`). This is the operation from which
the cup product `K₀^Y(X) × K₀^Z(X) → K₀^{Y ∩ Z}(X)` of Gillet–Soulé groups is built.

The tensor product is the total complex of the double complex `Eᵖ ⊗ F^q`, so it is bounded and its
terms are finite direct sums of the finite locally free modules `Eᵖ ⊗ F^q`. Tensoring with a finite
locally free module is exact (`SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree`), so the
column `Eᵖ ⊗ F` of this double complex has homology `Eᵖ ⊗ H(F)`, which is killed locally by a power
of `𝒦`. As there are finitely many columns and the formally supported modules form a Serre class,
the homology of `E ⊗ F` is formally supported on `V(𝒦)` (`CochainComplex.homologyIn_mapBifunctor`).
Exchanging the factors, it is also formally supported on `V(𝒥)`, hence on `V(𝒥 ⊔ 𝒦)`
(`TauCeti.FormalScheme.IdealSheafData.formallySupported_sup`). Only the homology of the tensor
product is controlled this way: it is computed by `Tor`, not by the tensor product of the homology
modules.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData}

/-- If `E` is a bounded complex of flat `𝒪_X`-modules, for instance of finite locally free ones, and
the homology of `F` is formally supported on `V(𝒦)`, then so is the homology of `E ⊗ F`. -/
theorem homologyIn_formallySupported_tensorObj_right {E F : CochainComplex X.Modules ℤ}
    [∀ p, PreservesFiniteLimits (tensorLeft (E.X p))] (hE : CochainComplex.bounded _ E)
    (hF : homologyIn 𝒦.formallySupported (.up ℤ) F) :
    homologyIn 𝒦.formallySupported (.up ℤ) (tensorObj E F) :=
  have (p : ℤ) : ((curriedTensor X.Modules).obj (E.X p)).PreservesHomology :=
    inferInstanceAs (tensorLeft (E.X p)).PreservesHomology
  CochainComplex.homologyIn_mapBifunctor _ F _ hE fun _ n ↦
    formallySupported_tensorObj_right _ (homologyIn_iff.mp hF n)

/-- If the homology of `E` is formally supported on `V(𝒥)` and `F` is a bounded complex of flat
`𝒪_X`-modules, for instance of finite locally free ones, then the homology of `E ⊗ F` is formally
supported on `V(𝒥)`. -/
theorem homologyIn_formallySupported_tensorObj_left {E F : CochainComplex X.Modules ℤ}
    [∀ q, PreservesFiniteLimits (tensorLeft (F.X q))]
    (hE : homologyIn 𝒥.formallySupported (.up ℤ) E) (hF : CochainComplex.bounded _ F) :
    homologyIn 𝒥.formallySupported (.up ℤ) (tensorObj E F) :=
  (homologyIn _ _).prop_of_iso (tensorBraiding F E)
    (homologyIn_formallySupported_tensorObj_right hF hE)

/-- The tensor product of a strict complex with support in `V(𝒥)` and a strict complex with support
in `V(𝒦)` is a strict complex with support in the intersection `V(𝒥 ⊔ 𝒦)`. -/
theorem strictComplexes_tensorObj {E F : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E)
    (hF : 𝒦.strictComplexes F) : (𝒥 ⊔ 𝒦).strictComplexes (tensorObj E F) := by
  obtain ⟨hEb, hEt, hEh⟩ := strictComplexes_iff.mp hE
  obtain ⟨hFb, hFt, hFh⟩ := strictComplexes_iff.mp hF
  have ht (p q : ℤ) : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X p ⊗ F.X q) :=
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_tensor (hEt p) (hFt q)
  refine strictComplexes_iff.mpr
    ⟨?_, termsIn_iff.mp (CochainComplex.termsIn_mapBifunctor _ F _ hEb ht), fun n ↦ ?_⟩
  · obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ E).mp hEb
    obtain ⟨c, d, _, _⟩ := (CochainComplex.bounded_iff _ F).mp hFb
    refine (CochainComplex.bounded_iff _ _).mpr ⟨a + c, b + d, ?_, ?_⟩
    · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
        CochainComplex.isZero_tensorObj_X E F (a := a) (b := b) (c := c) (d := d) (.inl hi)
    · exact (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦
        CochainComplex.isZero_tensorObj_X E F (a := a) (b := b) (c := c) (d := d) (.inr hi)
  -- Finite locally free modules are flat.
  have (p : ℤ) : PreservesFiniteLimits (tensorLeft (E.X p)) :=
    have := (hEt p).1; have := (hEt p).2
    have := SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree (E.X p); inferInstance
  have (q : ℤ) : PreservesFiniteLimits (tensorLeft (F.X q)) :=
    have := (hFt q).1; have := (hFt q).2
    have := SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree (F.X q); inferInstance
  rw [formallySupported_sup]
  exact ⟨homologyIn_iff.mp (homologyIn_formallySupported_tensorObj_left
      (homologyIn_iff.mpr hEh) hFb) n,
    homologyIn_iff.mp (homologyIn_formallySupported_tensorObj_right hEb
      (homologyIn_iff.mpr hFh)) n⟩

end TauCeti.FormalScheme.IdealSheafData
