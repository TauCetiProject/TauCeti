/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.Disk
public import TauCeti.Algebra.Homology.FiniteDomination

/-!
# A finite domination whose endomorphism is not idempotent

For a finite domination `V ⟶ F(D) ⟶ V`, the endomorphism `F(D) ⟶ V ⟶ F(D)` is idempotent up to
homotopy. This file checks that it need not be idempotent: the contractible complex `ℤ = ℤ`
dominates itself through multiplication by `2` and the identity, and the resulting endomorphism is
multiplication by `2`. So the dominating complex, with this endomorphism, is not a complex over the
idempotent completion, and `TauCeti.FiniteDomination.rectification` cannot be proved by splitting it
degree by degree.

## Main results

* `TauCeti.FiniteDominationChecks.homotopyIdempotent_comp_self_ne`: the endomorphism of this
  domination is not idempotent.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteDominationChecks

/-- The complex `ℤ --𝟙--> ℤ` in degrees `-1` and `0`. -/
noncomputable abbrev intDisk : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.disk (ModuleCat.of ℤ ℤ)

/-- The complex `ℤ --𝟙--> ℤ` dominates itself through multiplication by `2` and the identity: both
their composite and the identity are null-homotopic. It is an abbreviation so that `simp` sees its
dominating complex and its chain maps. -/
noncomputable abbrev intDiskDomination :
    FiniteChainDomination (𝟭 (ModuleCat ℤ))
      (((𝟭 (ModuleCat ℤ)).mapHomologicalComplex (.up ℤ)).obj intDisk) where
  model := intDisk
  support := {-1, 0}
  isZeroOutside n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact CochainComplex.isZero_disk_X _ n hn.1 hn.2
  toModel := (2 : ℤ) • 𝟙 _
  fromModel := 𝟙 _
  homotopy :=
    let h := (𝟭 (ModuleCat ℤ)).mapHomotopy (CochainComplex.diskContraction _)
    (Homotopy.ofEq (by simp)).trans (((h.compLeft ((2 : ℤ) • 𝟙 _)).trans
      (Homotopy.ofEq (by simp))).trans (h.symm.trans (Homotopy.ofEq (by simp))))

/-- The endomorphism of the dominating complex is not idempotent: it is multiplication by `2`. -/
theorem homotopyIdempotent_comp_self_ne :
    intDiskDomination.homotopyIdempotent ≫ intDiskDomination.homotopyIdempotent ≠
      intDiskDomination.homotopyIdempotent := by
  intro h
  have h₂ : intDiskDomination.homotopyIdempotent =
      (2 : ℤ) • 𝟙 (((𝟭 (ModuleCat ℤ)).mapHomologicalComplex (.up ℤ)).obj intDisk) := by
    simp [FiniteChainDomination.homotopyIdempotent_def]
  -- In degree zero, multiplication by `4` would agree with multiplication by `2`.
  have h₀ : (4 : ℤ) • 𝟙 (intDisk.X 0) = (2 : ℤ) • 𝟙 (intDisk.X 0) := by
    rw [h₂, Preadditive.zsmul_comp, Category.id_comp, smul_smul] at h
    simpa using HomologicalComplex.congr_hom h 0
  have h₁ : (4 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) = (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) := by
    simpa using congr((CochainComplex.diskXIso₁ (ModuleCat.of ℤ ℤ)).inv ≫ $h₀ ≫
      (CochainComplex.diskXIso₁ (ModuleCat.of ℤ ℤ)).hom)
  simpa using congr($(h₁).hom (1 : ℤ))

end TauCeti.FiniteDominationChecks
