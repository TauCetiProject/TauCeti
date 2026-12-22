/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.NeatPoint
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel

/-!
# Examples of neat and non-neat levels

* For the additive group `𝔾ₐ = Spec K[X]`, every rational point is unipotent, so every level of
  `𝔾ₐ(𝔸_{K,f})`, for instance the compact open integral adeles, is a neat level.
* For `GL₁`, the whole group `GL₁(𝔸_{K,f})` is not a neat level over any field `L` in which
  `2 ≠ 0`: its arithmetic group at `x = 1` is all of `GL₁(K)`, which contains `-1`, a point of
  order two with eigenvalue `-1`.
-/

public section

open TauCeti TauCeti.AdelicPoints

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (L : Type*) [Field L] [Algebra K L]

-- Every level of the additive group is neat.
example (U : Subgroup (FiniteAdelicPoints R K (SymmetricAlgebra K K))) : IsNeatLevel L U :=
  isNeatLevel_of_forall_isUnipotentPoint (AdditiveGroup.isUnipotentPoint K) U

-- The whole of `GL₁(𝔸_{K,f})` is not a neat level: `Γ_{1,⊤} = GL₁(K)` contains `-1`.
example [NeZero (2 : L)] :
    ¬IsNeatLevel L
      (⊤ : Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K 1))) :=
  fun h ↦ GeneralLinear.not_isNeatPoint_diagGL_of_eq_neg_one (d := ![-1]) (i := 0) rfl
    (isNeatLevel_iff.mp h 1 _ (by simp))
