/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Tensor
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Stable splitting and Serre vanishing

Let `X` be proper over a Noetherian affine scheme. Suppose an endomorphism `g` of `X`
pulls the line bundles `A` and `L` back to their `(d+1)`st powers, and the structure
sheaf splits off `g_* A`. If `D = A ⊗ L^d` is ample, then `L` has no higher cohomology.
For a stable Frobenius splitting along an ample divisor and a nef line bundle,
these are the inputs to the vanishing argument.

The projection formula embeds the cohomology of `L ⊗ D^n` as a summand of
that of `L ⊗ D^((d+1)n+1)`. Iterate until Serre vanishing applies.

The affine comparison uses
`Scheme.Hom.subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor_of_isAffineHom`.
The asymptotic input is
`InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple`.

## Reference

For the stable Frobenius splitting case see Karen E. Smith,
[Tight Closure and Vanishing Theorems](https://www.osti.gov/etdeweb/servlets/purl/20854860#page=53),
Exercise 4.19.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

public section

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}}

/-- If the structure sheaf splits off `g_* A` for an affine morphism `g`, then
vanishing of the degree `q` cohomology of `C ≅ A ⊗ g^* B` implies the same for `B`. -/
theorem subsingleton_cohomology_of_split_pushforward {Y : Scheme.{u}}
    (B : InvertibleSheaf Y) (g : X ⟶ Y) [IsAffineHom g] (A C : InvertibleSheaf X)
    (split : Retract (𝟙_ Y.Modules) ((Scheme.Modules.pushforward g).obj A.obj))
    (he : LineBundleClass.mk A * LineBundleClass.pullback g (LineBundleClass.mk B) =
      LineBundleClass.mk C) (q : ℕ) (h : Subsingleton (Cohomology C.obj q)) :
    Subsingleton (Cohomology B.obj q) := by
  rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorObj] at he
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  have := InvertibleSheaf.isQuasicoherent_obj A
  have htwist := (Scheme.Modules.subsingleton_cohomology_congr e q).mpr h
  have hp := (g.subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor_of_isAffineHom
    A.obj B.obj (eqToIso (InvertibleSheaf.pullback_obj_obj g B).symm) q).mp htwist
  let r := ((Retract.ofIso (λ_ B.obj).symm).trans
    (split.map (tensorRight B.obj))).map (cohomologyFunctor Y q)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (IsZero.of_mono r.i (AddCommGrpCat.isZero_iff_subsingleton.mpr hp))

open LineBundleClass in
/-- On a scheme proper over a Noetherian affine base, let `g` pull `L` and `A` back to
their `(d+1)`st powers. If the structure sheaf splits off `g_* A` and `A ⊗ L^d` is ample,
then `L` has no positive cohomology. For a stable Frobenius splitting take `d+1 = p^e`. -/
theorem subsingleton_cohomology_of_split_pushforward_of_isAmple
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (L : InvertibleSheaf X) (f : X ⟶ Spec (.of R)) [IsProper f]
    (g : X ⟶ X) (A : InvertibleSheaf X)
    (split : Retract (𝟙_ X.Modules) ((Scheme.Modules.pushforward g).obj A.obj))
    (d : ℕ) (hL : LineBundleClass.pullback g (mk L) = mk L ^ (d + 1))
    (hA : LineBundleClass.pullback g (mk A) = mk A ^ (d + 1))
    (hamp : (mk A * mk L ^ d).IsAmple) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology L.obj q) := by
  let D := A ⊗ TauCeti.tensorPow L d
  have hD : mk D = mk A * mk L ^ d := by
    unfold D
    rw [mk_tensorObj, mk_tensorPow]
  have hD' : LineBundleClass.pullback g (mk D) = mk D ^ (d + 1) := by
    simp only [hD, pullback_mul, pullback_pow, hA, hL, mul_pow, pow_right_comm]
  have hDa : (mk D).IsAmple := hD.symm ▸ hamp
  -- No compatibility of g with the base is needed to derive affineness.
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  have : IsAffineHom g :=
    g.isAffineHom_of_isProper_of_isAmple_pullback f (L := mk D)
      (by rw [hD']; exact hDa.pow (Nat.succ_pos d))
  have := InvertibleSheaf.isQuasicoherent_obj L
  have := InvertibleSheaf.isFiniteType_obj L
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (D.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple
      hDa f L.obj)
  -- At index n the line is L ⊗ D^n. One pullback followed by tensoring with A
  -- increases this index by at least one, even when d = 0.
  let B (n : ℕ) := L ⊗ TauCeti.tensorPow D n
  have hb (n : ℕ) : mk (B n) = mk L * mk D ^ n := by
    unfold B
    rw [mk_tensorObj, mk_tensorPow]
  have hi (k n : ℕ) (hn : N ≤ n + k) : Subsingleton (Cohomology (B n).obj q) := by
    induction k generalizing n with
    | zero =>
      simp only [B, ObjectProperty.tensorObj_obj, InvertibleSheaf.tensorPow_obj]
      exact hN n hn q hq
    | succ k ih =>
      have hn' : N ≤ ((d + 1) * n + 1) + k := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine subsingleton_cohomology_of_split_pushforward (B n) g A _ split ?_ q (ih _ hn')
      simp only [hb, pullback_mul, pullback_pow, hL, hD']
      simp only [hD, pow_succ, pow_mul]
      ac_rfl
  -- The zeroth tensor power is the unit, so the right unitor identifies B 0 with L.
  exact (Scheme.Modules.subsingleton_cohomology_congr (ρ_ L.obj) q).mp (hi N 0 (by omega))

end TauCeti.AlgebraicGeometry.InvertibleSheaf
