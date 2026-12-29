/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Decomposition
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.TensorPower
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Homogeneous components of a representation of the general linear group

The **homogeneous component** of degree `d` of a representation `ρ` of `GL n k` is the sum of its
weight spaces of weights `l` with `l₁ + ⋯ + lₙ = d` (`Representation.homogeneousComponent`). The
scalar matrix `z` acts on it by `z ^ d`.

Now let `k` be a domain with infinitely many units, and let the representation be torsion-free as a
`k`-module; both hold over an infinite field. If the weight spaces span the representation, then
conversely every vector on which each scalar matrix `z` acts by `z ^ d` is homogeneous of degree `d`
(`Representation.mem_homogeneousComponent_iff`). Scalar matrices are central, so the homogeneous
components are then subrepresentations (`Representation.homogeneousSubrepresentation`), and the
representation is their internal direct sum. This applies to every rational representation of
`GL n ℂ` (`TauCeti.IsRationalRep.isInternal_homogeneousComponent`), whose weight spaces span it by
`TauCeti.IsRationalRep.iSup_weightSpace_eq_top`. In particular an irreducible representation over
an infinite field that is spanned by its weight spaces, such as an irreducible rational one, is
homogeneous.

The decomposition is coarser than the weight-space decomposition, but, unlike the weight spaces, its
summands are stable under the whole group.

## Main definitions

* `Representation.homogeneousComponent`: the sum of the weight spaces of coordinate sum `d`.
* `Representation.homogeneousSubrepresentation`: the homogeneous component as a subrepresentation,
  for a torsion-free representation spanned by its weight spaces, over a domain with infinitely many
  units.

## Main results

* `Representation.apply_scalar_of_mem_homogeneousComponent`: the scalar matrix `z` acts on the
  component of degree `d` by `z ^ d`.
* `Representation.homogeneousComponent_tensorPowerRep`: the `d`-fold tensor power of the standard
  representation is homogeneous of degree `d`.
* `Representation.mem_homogeneousComponent_iff`: for a torsion-free representation spanned by its
  weight spaces, over a domain with infinitely many units, this characterizes the component of
  degree `d`.
* `Representation.iSupIndep_homogeneousComponent`: the homogeneous components of a torsion-free
  representation over a domain with infinitely many units are independent.
* `Representation.existsUnique_homogeneousComponent_eq_top_of_iSup_eq_top`: an irreducible
  representation spanned by its weight spaces, over an infinite field, is homogeneous of exactly one
  degree.
* `TauCeti.IsRationalRep.isInternal_homogeneousComponent`: **a rational representation of `GL n ℂ`
  is the internal direct sum of its homogeneous components.**
* `TauCeti.IsRationalRep.existsUnique_homogeneousComponent_eq_top`: an irreducible rational
  representation of `GL n ℂ` is homogeneous of exactly one degree.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Chapter 7, Appendix 2,
  pp. 441–442, and Theorem A2.4(III).
* Adapted from
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/Character/HomogeneousComponent.lean`, by Colin Defant
  (Apache-2.0). There the component of degree `d` is defined by the action of the scalar matrices;
  here that description is `Representation.mem_homogeneousComponent_iff`.
-/

public section

open Matrix TauCeti

namespace Representation

section CommRing

variable {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W] {n : ℕ}
  {ρ : Representation k (GL (Fin n) k) W} {d : ℤ}

/-- The **homogeneous component** of degree `d` of a representation of `GL n k`: the sum of the
weight spaces of the weights `l` with `l₁ + ⋯ + lₙ = d`. -/
def homogeneousComponent (ρ : Representation k (GL (Fin n) k) W) (d : ℤ) : Submodule k W :=
  ⨆ (l : Fin n → ℤ) (_ : ∑ i, l i = d), weightSpace ρ l

/-- The defining formula of the homogeneous component. -/
theorem homogeneousComponent_def (ρ : Representation k (GL (Fin n) k) W) (d : ℤ) :
    ρ.homogeneousComponent d = ⨆ (l : Fin n → ℤ) (_ : ∑ i, l i = d), weightSpace ρ l :=
  (rfl)

/-- A submodule contains the homogeneous component of degree `d` exactly when it contains the weight
spaces of coordinate sum `d`. -/
theorem homogeneousComponent_le_iff {p : Submodule k W} :
    ρ.homogeneousComponent d ≤ p ↔ ∀ l : Fin n → ℤ, ∑ i, l i = d → weightSpace ρ l ≤ p :=
  iSup₂_le_iff

/-- A weight space lies in the homogeneous component whose degree is the coordinate sum of the
weight. -/
theorem weightSpace_le_homogeneousComponent (ρ : Representation k (GL (Fin n) k) W)
    (l : Fin n → ℤ) : weightSpace ρ l ≤ ρ.homogeneousComponent (∑ i, l i) :=
  homogeneousComponent_le_iff.mp le_rfl l rfl

/-- The homogeneous components have the same span as the weight spaces. -/
theorem iSup_homogeneousComponent (ρ : Representation k (GL (Fin n) k) W) :
    ⨆ d, ρ.homogeneousComponent d = ⨆ l : Fin n → ℤ, weightSpace ρ l :=
  le_antisymm (iSup_le fun _ => homogeneousComponent_le_iff.mpr fun l _ => le_iSup _ l)
    (iSup_le fun l => (ρ.weightSpace_le_homogeneousComponent l).trans (le_iSup _ _))

/-- The homogeneous component of degree `d` consists of joint eigenvectors of the scalar matrices,
with eigenvalues `z ^ d`. -/
private theorem homogeneousComponent_le_iInf_eigenspace
    (ρ : Representation k (GL (Fin n) k) W) (d : ℤ) :
    ρ.homogeneousComponent d ≤
      ⨅ z : kˣ,
        Module.End.eigenspace (ρ (GeneralLinearGroup.scalar (Fin n) z)) ((z ^ d : kˣ) : k) :=
  homogeneousComponent_le_iff.mpr fun _ hl _ hw => (Submodule.mem_iInf _).mpr fun z =>
    Module.End.mem_eigenspace_iff.mpr (hl ▸ apply_scalar_of_mem_weightSpace hw z)

/-- **The scalar matrix `z` acts on the homogeneous component of degree `d` by `z ^ d`.** -/
theorem apply_scalar_of_mem_homogeneousComponent {w : W} (hw : w ∈ ρ.homogeneousComponent d)
    (z : kˣ) : ρ (GeneralLinearGroup.scalar (Fin n) z) w = ((z ^ d : kˣ) : k) • w :=
  Module.End.mem_eigenspace_iff.mp
    ((Submodule.mem_iInf _).mp (ρ.homogeneousComponent_le_iInf_eigenspace d hw) z)

/-- **The `d`-fold tensor power of the standard representation of `GL n k` is homogeneous of degree
`d`.** -/
@[simp]
theorem homogeneousComponent_tensorPowerRep (k : Type*) [CommRing k] (n d : ℕ) :
    (tensorPowerRep k n d).homogeneousComponent d = ⊤ := by
  rw [← top_le_iff, ← (tensorPowerBasis k n d).span_eq, Submodule.span_le, Set.range_subset_iff]
  intro f
  -- The basis tensor of `f` has as weight the multiplicity vector of `f`, of coordinate sum `d`.
  have hsum := ((exists_sym_weightOfMultiset_eq_iff _).mp ⟨Sym.ofFn f, rfl⟩).2
  exact hsum ▸ weightSpace_le_homogeneousComponent _ _ (basis_mem_weightSpace_tensorPowerRep f)

end CommRing

section IsDomain

variable {k W : Type*} [CommRing k] [IsDomain k] [Infinite kˣ] [AddCommGroup W] [Module k W]
  [Module.IsTorsionFree k W] {n : ℕ} {ρ : Representation k (GL (Fin n) k) W}

/-- **The homogeneous components of a torsion-free representation are independent**, over a domain
with infinitely many units: the scalar matrices act on them by distinct characters. -/
theorem iSupIndep_homogeneousComponent (ρ : Representation k (GL (Fin n) k) W) :
    iSupIndep ρ.homogeneousComponent :=
  ((iSupIndep_iInf_eigenspace fun z : kˣ => ρ (GeneralLinearGroup.scalar (Fin n) z)).comp
    (Units.val_zpow_injective_of_infinite k)).mono ρ.homogeneousComponent_le_iInf_eigenspace

/-- **A torsion-free representation spanned by its weight spaces is the internal direct sum of its
homogeneous components**, over a domain with infinitely many units. -/
theorem isInternal_homogeneousComponent_of_iSup_eq_top (h : ⨆ l, weightSpace ρ l = ⊤) :
    DirectSum.IsInternal ρ.homogeneousComponent :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ρ.iSupIndep_homogeneousComponent, ρ.iSup_homogeneousComponent.trans h⟩

/-- **The homogeneous component of degree `d` consists of the vectors on which every scalar matrix
`z` acts by `z ^ d`**, for a torsion-free representation spanned by its weight spaces over a domain
with infinitely many units. -/
theorem mem_homogeneousComponent_iff (h : ⨆ l, weightSpace ρ l = ⊤) {d : ℤ} {w : W} :
    w ∈ ρ.homogeneousComponent d ↔
      ∀ z : kˣ, ρ (GeneralLinearGroup.scalar (Fin n) z) w = ((z ^ d : kˣ) : k) • w := by
  rw [← iInf_eigenspace_eq_of_iSup_eq_top (fun z : kˣ => ρ (GeneralLinearGroup.scalar (Fin n) z))
    ρ.homogeneousComponent_le_iInf_eigenspace (ρ.iSup_homogeneousComponent.trans h)
    (Units.val_zpow_injective_of_infinite k) d]
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- **The homogeneous component of degree `d` as a subrepresentation**, for a torsion-free
representation spanned by its weight spaces over a domain with infinitely many units. It is stable
under the group because scalar matrices are central. -/
def homogeneousSubrepresentation (ρ : Representation k (GL (Fin n) k) W)
    (h : ⨆ l, weightSpace ρ l = ⊤) (d : ℤ) : Subrepresentation ρ where
  toSubmodule := ρ.homogeneousComponent d
  apply_mem_toSubmodule g w hw := (mem_homogeneousComponent_iff h).mpr fun z => by
    rw [← mul_apply_eq_comp, ← map_mul, GeneralLinearGroup.scalar_commute, map_mul,
      mul_apply_eq_comp, apply_scalar_of_mem_homogeneousComponent hw, map_smul]

/-- The underlying submodule of `Representation.homogeneousSubrepresentation` is the homogeneous
component. -/
@[simp]
theorem toSubmodule_homogeneousSubrepresentation (h : ⨆ l, weightSpace ρ l = ⊤) (d : ℤ) :
    (ρ.homogeneousSubrepresentation h d).toSubmodule = ρ.homogeneousComponent d :=
  (rfl)

/-- Membership in `Representation.homogeneousSubrepresentation` is membership in the homogeneous
component. -/
@[simp]
theorem mem_homogeneousSubrepresentation {h : ⨆ l, weightSpace ρ l = ⊤} {d : ℤ} {w : W} :
    w ∈ ρ.homogeneousSubrepresentation h d ↔ w ∈ ρ.homogeneousComponent d := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_homogeneousSubrepresentation]

end IsDomain

section Field

variable {k W : Type*} [Field k] [Infinite kˣ] [AddCommGroup W] [Module k W] {n : ℕ}
  {ρ : Representation k (GL (Fin n) k) W}

/-- **An irreducible representation spanned by its weight spaces is homogeneous** of exactly one
degree, over an infinite field. -/
theorem existsUnique_homogeneousComponent_eq_top_of_iSup_eq_top [ρ.IsIrreducible]
    (h : ⨆ l, weightSpace ρ l = ⊤) : ∃! d : ℤ, ρ.homogeneousComponent d = ⊤ := by
  have hne : (⊥ : Submodule k W) ≠ ⊤ := fun hbot =>
    bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective hbot)
  -- Some homogeneous component is nonzero, hence everything.
  obtain ⟨d, hd⟩ : ∃ d, ρ.homogeneousComponent d ≠ ⊥ := by
    by_contra! hbot
    exact hne (by simpa [hbot] using ρ.iSup_homogeneousComponent.trans h)
  have htop : ρ.homogeneousSubrepresentation h d = ⊤ := (eq_bot_or_eq_top _).resolve_left
    fun hbot => hd (by simpa using congrArg Subrepresentation.toSubmodule hbot)
  have hd' : ρ.homogeneousComponent d = ⊤ := by
    simpa using congrArg Subrepresentation.toSubmodule htop
  refine ⟨d, hd', fun e he => by_contra fun hed => hne ?_⟩
  have hdisj := ρ.iSupIndep_homogeneousComponent.pairwiseDisjoint hed
  rw [Function.onFun, he, hd', disjoint_self] at hdisj
  exact hdisj.symm

end Field

end Representation

namespace TauCeti.IsRationalRep

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **The homogeneous decomposition**: a rational representation of `GL n ℂ` is the internal direct
sum of its homogeneous components. -/
theorem isInternal_homogeneousComponent (h : IsRationalRep ρ) :
    DirectSum.IsInternal ρ.homogeneousComponent :=
  Representation.isInternal_homogeneousComponent_of_iSup_eq_top h.iSup_weightSpace_eq_top

/-- **An irreducible rational representation of `GL n ℂ` is homogeneous** of exactly one degree. -/
theorem existsUnique_homogeneousComponent_eq_top [ρ.IsIrreducible] (h : IsRationalRep ρ) :
    ∃! d : ℤ, ρ.homogeneousComponent d = ⊤ :=
  Representation.existsUnique_homogeneousComponent_eq_top_of_iSup_eq_top h.iSup_weightSpace_eq_top

end TauCeti.IsRationalRep
