/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Classification
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Kummer
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Kummer classes as line bundles with trivialized power

The groupoid of roots of the tensor unit has objects `(L, φ : L^n ≅ 𝒪)`.
Over each Picard class killed by `n`, the trivializations modulo isomorphism
are parametrized, after choosing an origin, by units modulo `n`-th powers.
For `n ≠ 0`, comparison with the fppf Kummer sequence gives a set equivalence
over the `n`-torsion subgroup of the Picard group.
This description uses choices of origins in the fibres and asserts no naturality.

See Stacks Project, Lemma 59.28.5 (040Q).
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {n : ℕ}

local notation "O" => 𝟙_ (InvertibleSheaf X)
local notation "P" => Root O n
local notation "T" => MonoidHom.ker (powMonoidHom (α := LineBundleClass X) n)

open _root_.AlgebraicGeometry.Scheme

/-- For `n ≠ 0`, first fppf cohomology with coefficients in `μ_n` classifies, as a set,
line bundles equipped with a trivialization of their `n`-th tensor power up to isomorphism.
The projection agrees with the map on cohomology induced by inclusion in the units. -/
theorem exists_fppfMuH1_equiv_skeleton (hn : n ≠ 0) :
    ∃ e : Sheaf.H.{u + 1} ((fppfSheafLift X).obj (mu X n)) 1 ≃ Skeleton P,
      ∀ y (R : P), e y = toSkeleton R →
        lineBundleClassMulEquivFppfH1 X (torsionClass R) =
          .ofAdd (Sheaf.H.map ((fppfSheafLift X).map (muToGm X n)) 1 y) := by
  obtain ⟨hi, he, hp⟩ := fppf_kummer_sequence X hn
  let p := fppfKummerProj X n
  obtain ⟨e, he'⟩ := exists_equiv_skeleton (X := X) (n := n)
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp
  let b := (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr he.monoidHom_ker_eq.symm)
  let g := (Subgroup.groupEquivQuotientProdSubgroup (s := p.ker)).trans
    (Equiv.prodCongr a.toEquiv b.symm.toEquiv)
  have hproj (x) : (g x).1 = p x := by
    simp only [g, a, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Subgroup.groupEquivQuotientProdSubgroup_apply_fst, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]
  refine ⟨Multiplicative.ofAdd.trans (g.trans e), fun y R h ↦ ?_⟩
  have ht := he' (g (.ofAdd y)) R h
  rw [hproj] at ht
  exact (congrArg (fun t : T ↦ lineBundleClassMulEquivFppfH1 X t) ht).trans
    (lineBundleClassMulEquivFppfH1_fppfKummerProj X _)

end TauCeti.AlgebraicGeometry.LineBundle.Root
