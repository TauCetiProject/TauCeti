/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Resolution.Unbounded.Basic
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic.Abel

/-!
# The comparison theorem for unbounded projective resolutions in exact categories

Let `r` and `r'` be projective resolutions relative to an exact structure `E`, of objects `r.Z 0`
and `r'.Z 0`. Every morphism `f : r.Z 0 ⟶ r'.Z 0` lifts to a chain map between the spliced
complexes compatible with the augmentations, and two such lifts are chain homotopic. So the
complexes of two relative projective resolutions of isomorphic objects are homotopy equivalent.

The lift is built one conflation at a time: a map of syzygies `Zₙ ⟶ Z'ₙ` lifts to `Xₙ ⟶ X'ₙ`
along the deflation `X'ₙ ↠ Z'ₙ`, and this restricts to the next syzygies `Zₙ₊₁ ⟶ Z'ₙ₊₁`. For the
homotopy, a map `Xₙ ⟶ X'ₙ` killed by the deflation `X'ₙ ↠ Z'ₙ` factors through the differential
`X'ₙ₊₁ ⟶ X'ₙ`.

This is the unbounded counterpart of the comparison theorem for
`TauCeti.ExactStructure.FiniteResolution`, and the version relative to an exact structure of
Mathlib's `CategoryTheory.ProjectiveResolution.lift`, `liftHomotopy` and `homotopyEquiv`, by
Markus Himmel, Kim Morrison, Jakob von Raumer and Joël Riou, whose names are kept here.

## Main definitions

* `TauCeti.ExactStructure.ProjectiveResolution.lift`: the chain map lifting a morphism of the
  resolved objects.
* `TauCeti.ExactStructure.ProjectiveResolution.liftHomotopy`: two lifts of a morphism are
  homotopic.
* `TauCeti.ExactStructure.ProjectiveResolution.homotopyEquiv`: resolutions of isomorphic objects
  have homotopy equivalent complexes.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 12.
-/

public section

namespace TauCeti.ExactStructure.ProjectiveResolution

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

section Lift

variable (r r' : E.ProjectiveResolution) (f : r.Z 0 ⟶ r'.Z 0)

/-- The map of syzygies induced by a map of the preceding syzygies. -/
private noncomputable def liftSyzygyStep (n : ℕ) (u : r.Z n ⟶ r'.Z n) :
    r.Z (n + 1) ⟶ r'.Z (n + 1) :=
  (E.isKernelCokernelPair _ (r'.conflation n)).lift
    (r.ι n ≫ (r.projective n).factorThru (r'.isDeflation_π n) (r.π n ≫ u)) (by simp)

/-- The maps of syzygies induced by a map of the resolved objects. -/
private noncomputable def liftSyzygy : ∀ n, r.Z n ⟶ r'.Z n
  | 0 => f
  | n + 1 => liftSyzygyStep r r' n (liftSyzygy n)

/-- The components of the comparison map. -/
private noncomputable def liftX (n : ℕ) : r.X n ⟶ r'.X n :=
  (r.projective n).factorThru (r'.isDeflation_π n) (r.π n ≫ liftSyzygy r r' f n)

private theorem liftX_comp_π (n : ℕ) :
    liftX r r' f n ≫ r'.π n = r.π n ≫ liftSyzygy r r' f n := by
  simp [liftX]

private theorem liftSyzygy_succ_comp_ι (n : ℕ) :
    liftSyzygy r r' f (n + 1) ≫ r'.ι n = r.ι n ≫ liftX r r' f n :=
  (E.isKernelCokernelPair _ (r'.conflation n)).lift_f _ _

/-- **The comparison map.** The chain map between the complexes of two relative projective
resolutions lifting a morphism of the resolved objects. -/
noncomputable def lift : r.complex ⟶ r'.complex :=
  ChainComplex.ofHom (liftX r r' f) fun n ↦ by
    rw [complex_d, complex_d, d_def, d_def, ← Category.assoc, liftX_comp_π, Category.assoc,
      Category.assoc, liftSyzygy_succ_comp_ι]

/-- The comparison map is compatible with the augmentations. -/
@[reassoc (attr := simp)]
theorem lift_f_zero_comp_π : (lift r r' f).f 0 ≫ r'.π 0 = r.π 0 ≫ f :=
  liftX_comp_π r r' f 0

end Lift

section Homotopy

variable {r r' : E.ProjectiveResolution}

/-- A map from a relative projective which is killed by the deflation `X'ₙ ↠ Z'ₙ` factors through
the differential `X'ₙ₊₁ ⟶ X'ₙ`. -/
theorem exists_comp_d_eq {P : C} (hP : E.isProjective P) {n : ℕ} (g : P ⟶ r'.X n)
    (hg : g ≫ r'.π n = 0) : ∃ h : P ⟶ r'.X (n + 1), h ≫ r'.complex.d (n + 1) n = g :=
  ⟨hP.factorThru (r'.isDeflation_π (n + 1))
    ((E.isKernelCokernelPair _ (r'.conflation n)).lift g hg), by
      rw [complex_d, d_def, isProjective.factorThru_comp_assoc]
      exact (E.isKernelCokernelPair _ (r'.conflation n)).lift_f g hg⟩

/-- A map killed by the differential `X'ₙ₊₁ ⟶ X'ₙ` is killed by the deflation `X'ₙ₊₁ ↠ Z'ₙ₊₁`. -/
theorem comp_π_eq_zero_of_comp_d_eq_zero {P : C} {n : ℕ} (g : P ⟶ r'.X (n + 1))
    (hg : g ≫ r'.complex.d (n + 1) n = 0) : g ≫ r'.π (n + 1) = 0 := by
  have := (r'.isInflation_ι n).mono
  rwa [← cancel_mono (r'.ι n), zero_comp, Category.assoc, ← d_def, ← complex_d]

/-- A chain map between the complexes of relative projective resolutions which vanishes after
augmentation is null-homotopic. -/
noncomputable def liftHomotopyZero (φ : r.complex ⟶ r'.complex) (hφ : φ.f 0 ≫ r'.π 0 = 0) :
    Homotopy φ 0 := by
  let s₀ := (exists_comp_d_eq (r.projective 0) (φ.f 0) hφ).choose
  have hs₀ : s₀ ≫ r'.complex.d 1 0 = φ.f 0 :=
    (exists_comp_d_eq (r.projective 0) (φ.f 0) hφ).choose_spec
  have h₁ := exists_comp_d_eq (r.projective 1) (φ.f 1 - r.complex.d 1 0 ≫ s₀)
    (comp_π_eq_zero_of_comp_d_eq_zero _ (by
      rw [Preadditive.sub_comp, Category.assoc, hs₀, φ.comm, sub_self]))
  refine Homotopy.mkInductive φ s₀ hs₀.symm h₁.choose (by rw [h₁.choose_spec]; abel) ?_
  intro n ⟨s, s', hs⟩
  have h := exists_comp_d_eq (r.projective (n + 2)) (φ.f (n + 2) - r.complex.d (n + 2) (n + 1) ≫ s')
    (comp_π_eq_zero_of_comp_d_eq_zero _ (by
      rw [Preadditive.sub_comp, φ.comm, hs, Preadditive.comp_add, ← Category.assoc,
        r.complex.d_comp_d, zero_comp, zero_add, Category.assoc, sub_self]))
  exact ⟨h.choose, by rw [h.choose_spec]; abel⟩

/-- Two lifts of the same morphism are homotopic. -/
noncomputable def liftHomotopy (f : r.Z 0 ⟶ r'.Z 0) (φ ψ : r.complex ⟶ r'.complex)
    (hφ : φ.f 0 ≫ r'.π 0 = r.π 0 ≫ f) (hψ : ψ.f 0 ≫ r'.π 0 = r.π 0 ≫ f) : Homotopy φ ψ :=
  Homotopy.equivSubZero.symm (liftHomotopyZero (φ - ψ) (by simp [Preadditive.sub_comp, hφ, hψ]))

variable (r r')

/-- The lift of the identity is homotopic to the identity. -/
noncomputable def liftIdHomotopy : Homotopy (lift r r (𝟙 _)) (𝟙 r.complex) :=
  liftHomotopy (𝟙 _) _ _ (by simp) (by simp)

/-- The lift of a composite is homotopic to the composite of the lifts. -/
noncomputable def liftCompHomotopy (r'' : E.ProjectiveResolution) (f : r.Z 0 ⟶ r'.Z 0)
    (g : r'.Z 0 ⟶ r''.Z 0) : Homotopy (lift r r'' (f ≫ g)) (lift r r' f ≫ lift r' r'' g) :=
  liftHomotopy (f ≫ g) _ _ (by simp) (by simp)

/-- **Uniqueness of relative projective resolutions up to homotopy.** Relative projective
resolutions of isomorphic objects have homotopy equivalent complexes. -/
noncomputable def homotopyEquiv (e : r.Z 0 ≅ r'.Z 0) : HomotopyEquiv r.complex r'.complex where
  hom := lift r r' e.hom
  inv := lift r' r e.inv
  homotopyHomInvId := liftHomotopy (𝟙 _) _ _ (by simp) (by simp)
  homotopyInvHomId := liftHomotopy (𝟙 _) _ _ (by simp) (by simp)

@[simp]
theorem homotopyEquiv_hom (e : r.Z 0 ≅ r'.Z 0) : (homotopyEquiv r r' e).hom = lift r r' e.hom :=
  (rfl)

@[simp]
theorem homotopyEquiv_inv (e : r.Z 0 ≅ r'.Z 0) : (homotopyEquiv r r' e).inv = lift r' r e.inv :=
  (rfl)

end Homotopy

end TauCeti.ExactStructure.ProjectiveResolution
