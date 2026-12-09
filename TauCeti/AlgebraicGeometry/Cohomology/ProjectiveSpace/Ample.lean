/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Ample line bundles with vanishing first cohomology

A scheme projective over a Noetherian ring admits an ample, globally generated line bundle with
vanishing first cohomology
(`Scheme.IsProjectiveOver.exists_isAmple_isGloballyGenerated_subsingleton_cohomology_one`).
The bundle is the pullback of a sufficiently high positive twist along an embedding into projective
space, as given by Serre vanishing.
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

universe u

/-- A scheme projective over a Noetherian ring carries an ample, globally generated line bundle
`B` with `H¹(X, B) = 0`: the pullback of a high twist `𝒪(m)` along a closed embedding into
projective space. -/
theorem exists_isAmple_isGloballyGenerated_subsingleton_cohomology_one (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ B : InvertibleSheaf X, (LineBundleClass.mk B).IsAmple ∧ B.IsGloballyGenerated ∧
      Subsingleton (Cohomology B.obj 1) := by
  obtain ⟨n, i, _, -⟩ := exists_isClosedImmersion_pi R (X := X)
  let P := Fin (n + 2) → R
  obtain ⟨m₀, hm₀⟩ := i.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf (𝟙_ X.Modules)
  let m : ℕ := m₀.toNat + 1
  have hm : 0 < m := Nat.succ_pos _
  let O : InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R P)) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R P) (m : ℤ),
      inferInstance⟩
  refine ⟨(InvertibleSheaf.pullback i).obj O, ?_, ?_, ?_⟩
  · rw [← LineBundleClass.pullback_mk]
    exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R P hm).pullback i
  · exact (Proj.isGloballyGenerated_twistingSheaf (_root_.SymmetricAlgebra.ι R P)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R P)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R P id (by simp)) m).pullback i
  · exact (Scheme.Modules.subsingleton_cohomology_congr (λ_ _) 1).mp
      (hm₀ m (by omega) 1 one_pos)

end AlgebraicGeometry.Scheme.IsProjectiveOver
