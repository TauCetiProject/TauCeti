/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.CategoryTheory.Monoidal.Closed.Products

/-!
# Cohomology of internal Hom out of a vector bundle

The cohomology of `𝓗om(P, G)` is additive in `P`, and vanishes in positive degrees when `P` is a
finite sum of copies of a sufficiently negative line bundle on a projective scheme. Since such
sums surject onto any given coherent sheaf `F`, there are enough vector bundles with no higher
cohomology in `𝓗om(-, G)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_ihom_biproduct`: the vanishing of
  `Hⁱ(X, 𝓗om(-, G))` passes to finite direct sums.
* `AlgebraicGeometry.Scheme.Modules.exists_epi_subsingleton_cohomology_ihom`: on a projective
  scheme over a Noetherian ring, every coherent sheaf `F` is a quotient of a vector bundle `P`
  with `Hⁱ(X, 𝓗om(P, G)) = 0` for all `i > 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Theorem 5.2 and Proposition 6.7.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- If `Hⁱ(X, 𝓗om(F j, G))` vanishes for each member of a finite family of sheaves of modules `F`,
it vanishes for their direct sum. -/
theorem subsingleton_cohomology_ihom_biproduct
    {J : Type*} [Finite J] (F : J → X.Modules) [HasBiproduct F] (G : X.Modules) (i : ℕ)
    (h : ∀ j, Subsingleton (Cohomology ((ihom (F j)).obj G) i)) :
    Subsingleton (Cohomology ((ihom (⨁ F)).obj G) i) := by
  classical
  have := Fintype.ofFinite J
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let e : (ihom (⨁ F)).obj G ≅ ⨁ fun j ↦ (ihom (F j)).obj G :=
    ((biproduct.isColimit F).isLimitFanPre G).conePointUniqueUpToIso (biproduct.isLimit _)
  let : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
  exact ((cohomologyBaseLinearEquivOfIso Γ(X, ⊤) e i).trans
    (cohomologyBiproductLinearEquiv Γ(X, ⊤) _ i)).toEquiv.subsingleton

/-- **Enough acyclic vector bundles.** Let `X` be projective over a Noetherian ring `R`, and let `F`
and `G` be quasi-coherent sheaves of finite type. Then `F` is a quotient of a vector bundle `P` with
`Hⁱ(X, 𝓗om(P, G)) = 0` for all `i > 0`: a finite sum of copies of a sufficiently negative line
bundle. -/
theorem exists_epi_subsingleton_cohomology_ihom
    (R : Type u) [CommRing R] [IsNoetherianRing R] [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (F G : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] [G.IsQuasicoherent] [G.IsFiniteType] :
    ∃ (P : X.Modules) (p : P ⟶ F), Epi p ∧ isFiniteLocallyFree X P ∧
      ∀ i > 0, Subsingleton (Cohomology ((ihom P).obj G) i) := by
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple R X
  obtain ⟨n₀, hn₀⟩ := F.exists_epi_biproduct_of_isAmple L hL
  obtain ⟨n, hn, hG⟩ := ((Filter.eventually_ge_atTop n₀).and
    (L.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hL (X ↘ Spec (.of R))
      G)).exists
  -- `K` is the line bundle `L^{⊗(-n)}`, so that `𝓗om(K, G) ≅ G ⊗ L^{⊗n}`.
  let K := (TauCeti.tensorPow L n).dual
  have hK : LineBundleClass.mk K = (LineBundleClass.mk L ^ n)⁻¹ := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow]
  obtain ⟨eK⟩ : Nonempty (K.dual.obj ≅ (TauCeti.tensorPow L n).obj) :=
    LineBundleClass.mk_eq_mk_iff.1 (by
      rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv])
  obtain ⟨m, p, hp⟩ := hn₀ n hn K hK
  have hKfree : isFiniteLocallyFree X K.obj :=
    Scheme.isInvertible_le_isFiniteLocallyFree X _ K.property
  refine ⟨_, p, hp,
    ObjectProperty.prop_of_isLimit_fan _ (biproduct.isLimit _) fun _ ↦ hKfree, fun i hi ↦
    subsingleton_cohomology_ihom_biproduct _ G i fun _ ↦ ?_⟩
  have : K.obj.IsLocallyFree := hKfree.1
  let e : (ihom K.obj).obj G ≅ G ⊗ TauCeti.tensorPow L.obj n :=
    ((asIso (TauCeti.dualTensorIhom K.obj)).app G).symm ≪≫ β_ _ _ ≪≫
      whiskerLeftIso G
        (eqToIso K.dual_obj.symm ≪≫ eK ≪≫ eqToIso (InvertibleSheaf.tensorPow_obj L n))
  have := hG i hi
  exact (cohomologyBaseLinearEquivOfIso R e i).toEquiv.subsingleton

end AlgebraicGeometry.Scheme.Modules
