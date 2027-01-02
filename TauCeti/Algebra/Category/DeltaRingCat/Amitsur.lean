/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.Algebra.Category.DeltaRingCat.Basic
public import TauCeti.Algebra.Category.Ring.PolynomialCechConerve
public import TauCeti.RingTheory.DeltaRing.MvPowerSeries

/-!
# The completed Amitsur complex of a polynomial ring, as a cosimplicial `δ`-ring

Let `A` be a `δ`-ring on which `p` is a nonzerodivisor. The power series rings `A⟦z₀, …, zₙ⟧`, with
the `δ`-structure extending the one of `A` by `δ(zᵢ) = 0`, form a cosimplicial `δ`-ring
`TauCeti.DeltaRingCat.completedAmitsur p A hA`, on which a monotone map `g` acts by `zᵢ ↦ z_{g i}`.
The equality `δ(zᵢ) = 0` is `TauCeti.DeltaRing.delta_X_mvPowerSeries`.

Its underlying cosimplicial ring is the Čech conerve `[n] ↦ A[z₀, …, zₙ]` of `A → A[z]`
(`TauCeti.CommRingCat.cechConervePolynomialIso`), completed in each degree along the augmentation
ideal `(z₀, …, zₙ)`: the inclusion of polynomials into power series is a map of cosimplicial rings
(`TauCeti.DeltaRingCat.mvPolynomialToCompletedAmitsur`), and in each degree it is the map into the
adic completion
(`TauCeti.DeltaRingCat.toAdicCompletionAlgEquiv_mvPolynomialToCompletedAmitsur_app`).
If `A` is `p`-adically complete, then `A⟦z₀, …, zₙ⟧` is complete for the ideal `(p, z₀, …, zₙ)`
(`MvPowerSeries.isAdicComplete_comap_constantCoeff`).

## Main definitions

* `TauCeti.DeltaRingCat.completedAmitsur`: the cosimplicial `δ`-ring `[n] ↦ A⟦z₀, …, zₙ⟧`.
* `TauCeti.DeltaRingCat.augmentedCompletedAmitsur`: its augmentation by the constants `A`.
* `TauCeti.DeltaRingCat.mvPolynomialToCompletedAmitsur`: the map from `[n] ↦ A[z₀, …, zₙ]`.

## References

* B. Antieau, A. Krause, T. Nikolaus, *On the K-theory of `ℤ/pⁿ`*,
  [arXiv:2405.04329](https://arxiv.org/abs/2405.04329), §2.3.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.DeltaRingCat

open DeltaRing

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [DeltaRing p A] (hA : IsRegular (p : A))

/-- The `δ`-ring `A⟦X_σ⟧` with the `δ`-structure `TauCeti.DeltaRing.mvPowerSeries`, for which
`δ (X i) = 0`, as an object of the category of `δ`-rings. -/
noncomputable abbrev ofMvPowerSeries (σ : Type) : DeltaRingCat.{u} p :=
  letI := mvPowerSeries p σ A hA
  of (MvPowerSeries σ A)

/-- **The completed Amitsur complex** of `A → A[z]`: the cosimplicial `δ`-ring
`[n] ↦ A⟦z₀, …, zₙ⟧` with `δ(zᵢ) = 0`, on which a monotone map `g` acts by `zᵢ ↦ z_{g i}`. -/
noncomputable abbrev completedAmitsur : CosimplicialObject (DeltaRingCat.{u} p) where
  obj n := ofMvPowerSeries p A hA (Fin (n.len + 1))
  map {m n} g :=
    letI := mvPowerSeries p (Fin (m.len + 1)) A hA
    letI := mvPowerSeries p (Fin (n.len + 1)) A hA
    ofHom (MvPowerSeries.rename g.toOrderHom).toRingHom
      (isDeltaMap_rename_mvPowerSeries hA g.toOrderHom)
  -- `toOrderHom` takes identities to `id` and composites to composites by definition
  map_id _ := hom_ext <| RingHom.ext fun f ↦ MvPowerSeries.rename_id_apply f
  map_comp f g := hom_ext <| RingHom.ext fun x ↦
    (MvPowerSeries.rename_rename f.toOrderHom g.toOrderHom x).symm

variable {p A}

/-- The transition map of the completed Amitsur complex along `g` sends `zᵢ` to `z_{g i}`. -/
theorem completedAmitsur_map_X {m n : SimplexCategory} (g : m ⟶ n) (i : Fin (m.len + 1)) :
    Hom.hom ((completedAmitsur p A hA).map g) (MvPowerSeries.X i : MvPowerSeries _ A) =
      (MvPowerSeries.X (g.toOrderHom i) : MvPowerSeries _ A) := by
  simp

/-- The transition maps of the completed Amitsur complex are the identity on constants. -/
theorem completedAmitsur_map_C {m n : SimplexCategory} (g : m ⟶ n) (a : A) :
    Hom.hom ((completedAmitsur p A hA).map g) (MvPowerSeries.C a : MvPowerSeries _ A) =
      (MvPowerSeries.C a : MvPowerSeries _ A) := by
  simp

variable (p A)

/-- The completed Amitsur complex, augmented by the constants `A → A⟦z₀⟧`. -/
noncomputable abbrev augmentedCompletedAmitsur :
    CosimplicialObject.Augmented (DeltaRingCat.{u} p) where
  left := of A
  right := completedAmitsur p A hA
  hom :=
    { app n :=
        letI := mvPowerSeries p (Fin (n.len + 1)) A hA
        ofHom MvPowerSeries.C (isDeltaMap_C_mvPowerSeries hA)
      naturality _ _ g := hom_ext <| RingHom.ext fun a ↦ (completedAmitsur_map_C hA g a).symm }

/-- The inclusions `A[z₀, …, zₙ] → A⟦z₀, …, zₙ⟧`, as a map from the Čech conerve of `A → A[z]` to
the cosimplicial ring underlying the completed Amitsur complex. In each degree it is the completion
along `(z₀, …, zₙ)`
(`TauCeti.DeltaRingCat.toAdicCompletionAlgEquiv_mvPolynomialToCompletedAmitsur_app`). -/
noncomputable abbrev mvPolynomialToCompletedAmitsur :
    CommRingCat.mvPolynomialCosimplicial A ⟶
      completedAmitsur p A hA ⋙ forget₂ (DeltaRingCat p) CommRingCat where
  app _ := CommRingCat.ofHom MvPolynomial.coeToMvPowerSeries.ringHom
  naturality _ _ g := by
    ext1
    refine RingHom.ext fun f ↦ ?_
    simpa using (MvPowerSeries.rename_coe g.toOrderHom f).symm

/-- In each degree, the map from the Čech conerve of `A → A[z]` to the completed Amitsur complex is
the map from `A[z₀, …, zₙ]` to its adic completion along `(z₀, …, zₙ)`, under the identification
`MvPowerSeries.toAdicCompletionAlgEquiv` of that completion with `A⟦z₀, …, zₙ⟧`. -/
theorem toAdicCompletionAlgEquiv_mvPolynomialToCompletedAmitsur_app (n : SimplexCategory)
    (f : MvPolynomial (Fin (n.len + 1)) A) :
    MvPowerSeries.toAdicCompletionAlgEquiv (Fin (n.len + 1)) A
        (((mvPolynomialToCompletedAmitsur p A hA).app n).hom f) =
      AdicCompletion.of (MvPolynomial.idealOfVars (Fin (n.len + 1)) A) _ f := by
  rw [CommRingCat.hom_ofHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPowerSeries.toAdicCompletionAlgEquiv_apply, MvPowerSeries.toAdicCompletion_coe]

end TauCeti.DeltaRingCat
