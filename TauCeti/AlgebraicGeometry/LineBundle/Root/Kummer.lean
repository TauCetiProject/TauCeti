/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Classification
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Kummer
import TauCeti.Algebra.Exact.Basic

/-!
# Kummer classes as line bundles with trivialized power

The groupoid of roots of the tensor unit has objects `(L, φ : L^n ≅ 𝒪)`. Over each Picard class
killed by `n`, the trivializations modulo isomorphism are parametrized, after choosing an origin,
by units modulo `n`-th powers. For `n ≠ 0`, comparison with the fppf Kummer sequence gives a set
equivalence over the `n`-torsion subgroup of the Picard group. Adding the Kummer boundary of a
global unit corresponds to rescaling the trivialization by that unit. This description uses choices
of origins in the fibres and asserts no naturality in `X`.

## References

* Stacks Project, Lemma 59.28.5 (040Q).
* The comparison by cosets is adapted from Tau Ceti PR #64801. We use
  `exists_equiv_skeleton_tensorUnit` and identify power classes with the quotient
  by the range of the power map.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {n : ℕ}

local notation "O" => 𝟙_ (InvertibleSheaf X)
local notation "P" => Root O n

open _root_.AlgebraicGeometry.Scheme

/-- For `n ≠ 0`, first fppf cohomology with coefficients in `μ_n` classifies, as a set, line bundles
equipped with a trivialization of their `n`-th tensor power up to isomorphism. The projection agrees
with the map on cohomology induced by inclusion in the units. Under the bijection, adding the Kummer
boundary of a global unit rescales the trivialization by that unit. -/
theorem exists_fppf_mu_h1_equiv_skeleton_tensorUnit (hn : n ≠ 0) :
    ∃ e : Sheaf.H.{u + 1} ((fppfSheafLift X).obj (mu X n)) 1 ≃ Skeleton P,
      (∀ y (R : P), e y = toSkeleton R →
        lineBundleClassMulEquivFppfH1 X (LineBundleClass.mk R.lineBundle) =
          .ofAdd (Sheaf.H.map ((fppfSheafLift X).map (muToGm X n)) 1 y)) ∧
      ∀ y (R : P) (v : Γ(X, ⊤)ˣ), e y = toSkeleton R →
        e (y + (fppfKummerBoundary X hn (QuotientGroup.mk v)).toAdd) =
          toSkeleton (R.rescale v) := by
  obtain ⟨hi, he, hp⟩ := fppf_kummer_sequence X hn
  obtain ⟨r, e, _, hr, hclass⟩ := exists_equiv_skeleton_tensorUnit (X := X) (n := n)
  -- The classification uses the quotient by the range of the power homomorphism.
  let c := QuotientGroup.quotientMulEquivOfEq
    (TauCeti.powerSubgroup_eq_range_powMonoidHom Γ(X, ⊤)ˣ n)
  have hc (u : Γ(X, ⊤)ˣ) : c (QuotientGroup.mk u) = QuotientGroup.mk u :=
    QuotientGroup.quotientMulEquivOfEq_mk _ u
  refine ⟨Multiplicative.ofAdd.trans ((he.equivProd hi hp).trans
    ((Equiv.prodCongr (.refl _) c.toEquiv).trans e)), fun y R h ↦ ?_, fun y R v h ↦ ?_⟩
  · simp only [Equiv.trans_apply] at h
    rw [hclass _ R h, Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply,
      he.equivProd_apply_fst, coe_fppfKummerProj, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  · obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (he.equivProd hi hp (.ofAdd y)).2
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← hw, hc, hr] at h
    simp only [Equiv.trans_apply, ofAdd_add, ofAdd_toAdd, he.equivProd_mul, Equiv.prodCongr_apply,
      Prod.map, Equiv.refl_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← hw,
      ← QuotientGroup.mk_mul, hc, hr]
    rw [mul_comm w v, ← rescale_rescale]
    exact toSkeleton_rescale_congr h v

end TauCeti.AlgebraicGeometry.LineBundle.Root
