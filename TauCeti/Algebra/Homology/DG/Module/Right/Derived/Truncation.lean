/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Derived.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation

/-!
# The canonical truncation on the derived category of right DG modules

Over a DG algebra concentrated in nonpositive degrees, the canonical truncation `τ^{≤ m}` is an
endofunctor of right DG modules (`TauCeti.DGRightModuleCat.truncLEFunctor`) that preserves
quasi-isomorphisms (`TauCeti.DGRightModuleCat.isQuasiIso_truncLEMap`). So it descends along the
localization to an endofunctor of the derived category
(`TauCeti.DGRightModuleCat.DerivedCategory.truncLEFunctor`), and the inclusions `τ^{≤ m} M ⟶ M`
descend to a natural transformation to the identity
(`TauCeti.DGRightModuleCat.DerivedCategory.ιTruncLENatTrans`). On a DG module, these are the
truncation and its inclusion, up to the lifting isomorphism
(`TauCeti.DGRightModuleCat.DerivedCategory.truncLEFunctorFactors`,
`TauCeti.DGRightModuleCat.DerivedCategory.ιTruncLENatTrans_app_Q_obj`).

## References

* B. Keller, *Deriving DG categories*, Sections 2--3.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §1.2 (truncations).
-/

public section

noncomputable section

open CategoryTheory Localization

namespace TauCeti.DGRightModuleCat.DerivedCategory

universe uR uA uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  (h : IsDGAlgebra 𝒜 d) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- **The canonical truncation `τ^{≤ m}` on the derived category** of right DG modules over a
nonpositively graded DG algebra: the truncation preserves quasi-isomorphisms
(`TauCeti.DGRightModuleCat.isQuasiIso_truncLEMap`), so it descends along the localization. -/
def truncLEFunctor (m : ℤ) : DerivedCategory.{uR, uA, uM} h ⥤ DerivedCategory.{uR, uA, uM} h :=
  lift (DGRightModuleCat.truncLEFunctor h h𝒜 m ⋙ Q h)
    (fun _ _ f hf ↦ (isIso_Q_map_iff_isQuasiIso _ _).2
      (isQuasiIso_truncLEMap ((quasiIsos_iff f).1 hf) m))
    (Q h)

/-- On a DG module, the derived truncation is its truncation, naturally. -/
def truncLEFunctorFactors (m : ℤ) :
    Q.{uR, uA, uM} h ⋙ truncLEFunctor h h𝒜 m ≅ DGRightModuleCat.truncLEFunctor h h𝒜 m ⋙ Q h :=
  Localization.fac _ _ _

instance (m : ℤ) :
    Lifting (Q.{uR, uA, uM} h) (quasiIsos h) (DGRightModuleCat.truncLEFunctor h h𝒜 m ⋙ Q h)
      (truncLEFunctor h h𝒜 m) :=
  ⟨truncLEFunctorFactors h h𝒜 m⟩

/-- The lifting isomorphism of the derived truncation is `truncLEFunctorFactors`. -/
@[simp]
theorem liftingIso_truncLEFunctor (m : ℤ) :
    Lifting.iso (Q.{uR, uA, uM} h) (quasiIsos h) (DGRightModuleCat.truncLEFunctor h h𝒜 m ⋙ Q h)
      (truncLEFunctor h h𝒜 m) = truncLEFunctorFactors h h𝒜 m :=
  (rfl)

/-- **The inclusions `τ^{≤ m} ⟶ 𝟭` on the derived category**, the natural transformation induced
by the inclusions `τ^{≤ m} M ⟶ M` of the canonical truncations. -/
def ιTruncLENatTrans (m : ℤ) : truncLEFunctor.{uR, uA, uM} h h𝒜 m ⟶ 𝟭 _ :=
  liftNatTrans (Q h) (quasiIsos h) _ (Q h) _ (𝟭 _)
    (Functor.whiskerRight (DGRightModuleCat.ιTruncLENatTrans h h𝒜 m) (Q h) ≫
      (Functor.leftUnitor _).hom)

variable {h} in
/-- On a DG module, the derived inclusion is the inclusion of its truncation, through the lifting
isomorphism. -/
@[simp]
theorem ιTruncLENatTrans_app_Q_obj (m : ℤ) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ιTruncLENatTrans h h𝒜 m).app ((Q h).obj M) =
      (truncLEFunctorFactors h h𝒜 m).hom.app M ≫
        (Q h).map ((DGRightModuleCat.ιTruncLENatTrans h h𝒜 m).app M) := by
  simp [ιTruncLENatTrans]

end TauCeti.DGRightModuleCat.DerivedCategory
