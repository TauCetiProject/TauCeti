/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.AlmostCRep
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Exact
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Extension
import TauCeti.LinearAlgebra.Pi

/-!
# Almost-split extensions of almost `ℂ_p`-representations

Given presentations of the two ends of an almost-split extension, the middle term has a
presentation whose dimension and signed height are the sums of the corresponding integers.
In particular the middle term is an almost `ℂ_p`-representation. These statements concern
the given presentations and use no independence theorem for dimension or height.

## References

* J.-M. Fontaine, *Presque C_p-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), §1.4, Théorème D(i) and §5.2.
-/

public section

open CategoryTheory

namespace TauCeti

open BanachRep

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Splitting the coordinates of `ℂ_p^(m+n)` gives the product of the two smaller Galois
representations. -/
noncomputable def padicComplexPowAddIso (m n : ℕ) :
    padicComplexPow p K (m + n) ≅ prod (padicComplexPow p K m) (padicComplexPow p K n) :=
  let e := LinearEquiv.piFinAppend ℚ_[p] ℂ_[p] m n
  let f : padicComplexPow p K (m + n) ⟶ prod (padicComplexPow p K m) (padicComplexPow p K n) :=
    ⟨⟨e.toLinearMap, by
        exact ((continuous_pi fun i => continuous_apply (Fin.castAdd n i)).prodMk
          (continuous_pi fun i => continuous_apply (Fin.natAdd m i))).congr
          fun x => (LinearEquiv.piFinAppend_apply ℚ_[p] ℂ_[p] m n x).symm⟩,
      fun σ x => by
        ext <;> simp [e, ContinuousRep.prod_apply, ContinuousRep.ofDistribMulAction_apply]⟩
  have := isIso_of_bijective f e.bijective
  asIso f

@[simp]
theorem padicComplexPowAddIso_hom_apply (m n : ℕ) (x : Fin (m + n) → ℂ_[p]) :
    (padicComplexPowAddIso p K m n).hom.hom x =
      (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i)) :=
  LinearEquiv.piFinAppend_apply ℚ_[p] ℂ_[p] m n x

@[simp]
theorem padicComplexPowAddIso_inv_apply (m n : ℕ) (x : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p])) :
    (padicComplexPowAddIso p K m n).inv.hom x = Fin.append x.1 x.2 := by
  let e := padicComplexPowAddIso p K m n
  apply (bijective_of_isIso e.hom).1
  have hx : e.hom.hom (e.inv.hom x) = x := congr($(e.inv_hom_id).hom x)
  rw [hx, padicComplexPowAddIso_hom_apply]
  simp

variable {p K} {X Z : BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)}
  {m n : ℕ}

/-- Presentations of two almost `ℂ_p`-representations give a presentation of their product,
adding both the dimensions and the heights. -/
theorem exists_almostIso_prod_padicComplexPow (a : AlmostIso X (padicComplexPow p K m))
    (b : AlmostIso Z (padicComplexPow p K n)) :
    ∃ e : AlmostIso (prod X Z) (padicComplexPow p K (m + n)), e.height = a.height + b.height := by
  obtain ⟨e, he⟩ := a.exists_prod b
  exact ⟨e.trans (.ofIso (padicComplexPowAddIso p K m n).symm), by simp [he]⟩

/-- Almost `ℂ_p`-representations are closed under binary products. -/
theorem IsAlmostCRep.prod (hX : IsAlmostCRep p K X) (hZ : IsAlmostCRep p K Z) :
    IsAlmostCRep p K (BanachRep.prod X Z) := by
  obtain ⟨m, ⟨a⟩⟩ := (isAlmostCRep_iff X).mp hX
  obtain ⟨n, ⟨b⟩⟩ := (isAlmostCRep_iff Z).mp hZ
  obtain ⟨e, -⟩ := exists_almostIso_prod_padicComplexPow a b
  exact (isAlmostCRep_iff _).mpr ⟨m + n, ⟨e⟩⟩

variable {S : ShortComplex (BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))}

/-- An almost-split extension admits a presentation of dimension and height the sums of
those of the given presentations of its ends. -/
theorem exists_almostIso_padicComplexPow_of_isAlmostSplit (hS : exactStructure.Conflation S)
    (hs : IsAlmostSplit S.g) (a : AlmostIso S.X₁ (padicComplexPow p K m))
    (b : AlmostIso S.X₃ (padicComplexPow p K n)) :
    ∃ e : AlmostIso S.X₂ (padicComplexPow p K (m + n)), e.height = a.height + b.height := by
  obtain ⟨hi, -, hex⟩ := (exactStructure_conflation_iff S).mp hS
  obtain ⟨e, he⟩ := hs.exists_almostIso_prod hi hex
  obtain ⟨d, hd⟩ := exists_almostIso_prod_padicComplexPow a b
  exact ⟨e.trans d, by simp [he, hd]⟩

/-- **Fontaine's almost-split extension criterion, sufficient direction.** An almost-split
extension of almost `ℂ_p`-representations is an almost `ℂ_p`-representation. -/
theorem isAlmostCRep_of_isAlmostSplit (hS : exactStructure.Conflation S)
    (hs : IsAlmostSplit S.g) (h₁ : IsAlmostCRep p K S.X₁) (h₃ : IsAlmostCRep p K S.X₃) :
    IsAlmostCRep p K S.X₂ := by
  obtain ⟨hi, -, hex⟩ := (exactStructure_conflation_iff S).mp hS
  obtain ⟨e, -⟩ := hs.exists_almostIso_prod hi hex
  exact (h₁.prod h₃).of_almostIso e

end TauCeti
