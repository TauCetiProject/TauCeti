/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace
public import TauCeti.CategoryTheory.Monoidal.Braided.Trace
public import TauCeti.CategoryTheory.Tannaka.FiberFunctor.Basic
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The rank of a fiber functor is the categorical dimension

Let `ω` be a fiber functor on a `k`-linear abelian braided monoidal category `C` over a commutative
`k`-algebra `R`, and let `X` be an object of `C` with a right dual `Y`. A braided monoidal functor
preserves traces. So if the trace of an endomorphism `f` of `X` is the scalar `c : k`, then the
trace of the endomorphism `ω f` of the finite projective module `ω X` is the image of `c` in `R`
(`TauCeti.FiberFunctor.projectiveTrace_map`). For `f = 𝟙 X` this says that the categorical dimension
of `X`, a scalar of `k`, is the image of the rank of `ω X` at every prime of `R`
(`TauCeti.FiberFunctor.eq_natCast_rankAtStalk`). The rank is a locally constant function on the
spectrum of `R` (`Module.isLocallyConstant_rankAtStalk`).

It follows that, when `C` has a fiber functor over some nonzero `R`, the dimension of every
dualizable object with scalar dimension is a natural number in `k`
(`TauCeti.FiberFunctor.exists_natCast_eq`,
`TauCeti.FiberFunctor.exists_braidedDim_eq_natCast_smul`). In characteristic zero the rank of
`ω X` is moreover constant and does not depend on `ω` (`TauCeti.FiberFunctor.rankAtStalk_obj_eq`).
In particular the dimensions of the objects of a Tannakian category are natural numbers, which is
the necessity of Deligne's criterion. For example super vector spaces have no fiber functor over a
nonzero ring in characteristic zero, because the odd line has dimension `-1`.

## References

* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87
  (1990), 7.1.
* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §1.
-/

public section

open CategoryTheory MonoidalCategory Module

universe w v₁ u u₁

namespace TauCeti.FiberFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {R : Type u} [CommRing R] [Algebra k R]
  (ω : FiberFunctor k C R) {X : C} (Y : C) [ExactPairing X Y]

/-- **Fiber functors preserve traces**: if the categorical trace of `f : X ⟶ X` is the scalar `c`,
the trace of the endomorphism `ω f` of the finite projective module `ω X` is the image of `c`. -/
theorem projectiveTrace_map {f : X ⟶ X} {c : k} (hc : braidedTrace Y f = c • 𝟙 (𝟙_ C)) :
    LinearMap.projectiveTrace R (ω.obj X) (ω.map f).hom = algebraMap k R c := by
  let := ω.toFunctor.mapExactPairing X Y
  -- Read the trace of `ω f` through the unit comparison of `ω`.
  have h : braidedTrace (ω.obj Y) (ω.map f) = algebraMap k R c • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
    have h := ω.toFunctor.map_braidedTrace Y (ω.obj Y) f
    rw [hc, ω.map_smul, CategoryTheory.Functor.map_id] at h
    rw [← cancel_mono (Functor.LaxMonoidal.ε ω.toFunctor),
      ← cancel_epi (Functor.OplaxMonoidal.η ω.toFunctor), ← h, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Functor.Monoidal.η_ε]
  rw [← LinearMap.projectiveTrace_eq_categoricalTrace (Y := ω.obj Y), ← braidedTrace_def, h]
  exact mul_one (algebraMap k R c)

/-- **The rank of a fiber functor is the categorical dimension**: if the dimension of `X` is the
scalar `c : k`, then `c` is the image in `k` of the rank of `ω X` at every prime of `R`. -/
theorem eq_natCast_rankAtStalk {c : k} (hc : braidedDim X Y = c • 𝟙 (𝟙_ C)) (p : PrimeSpectrum R) :
    c = rankAtStalk (ω.obj X) p := by
  -- The field `k` embeds into the localization of `R` at `p`, where the rank is the trace of `𝟙`.
  apply ((algebraMap R (Localization.AtPrime p.asIdeal)).comp (algebraMap k R)).injective
  rw [map_natCast, ← LinearMap.algebraMap_projectiveTrace_id p, RingHom.comp_apply,
    ← ω.projectiveTrace_map Y ((braidedTrace_id X Y).trans hc), ω.map_id, ModuleCat.hom_id]

include ω in
/-- **Dimensions are natural numbers** in the presence of a fiber functor over a nonzero ring: if
the dimension of `X` is the scalar `c : k`, then `c` is a natural number. -/
theorem exists_natCast_eq [Nontrivial R] {c : k} (hc : braidedDim X Y = c • 𝟙 (𝟙_ C)) :
    ∃ n : ℕ, (n : k) = c :=
  let p : PrimeSpectrum R := Classical.arbitrary _
  ⟨_, (ω.eq_natCast_rankAtStalk Y hc p).symm⟩

include ω in
/-- **Necessity of Deligne's dimension criterion**: if every endomorphism of the unit of `C` is a
scalar and `C` has a fiber functor over a nonzero ring, then the dimension of every object with a
right dual is a natural number. -/
theorem exists_braidedDim_eq_natCast_smul [Nontrivial R]
    (hC : Function.Surjective (algebraMap k (End (𝟙_ C)))) :
    ∃ n : ℕ, braidedDim X Y = (n : k) • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective hC (braidedDim X Y)
  obtain ⟨n, rfl⟩ := ω.exists_natCast_eq Y hc.symm
  exact ⟨n, hc.symm⟩

/-- In characteristic zero, an object whose dimension is the natural number `n` has constant rank
`n` under every fiber functor. -/
theorem rankAtStalk_obj_eq [CharZero k] {n : ℕ} (hn : braidedDim X Y = (n : k) • 𝟙 (𝟙_ C)) :
    rankAtStalk (R := R) (ω.obj X) = n :=
  funext fun p ↦ Nat.cast_injective (R := k) (ω.eq_natCast_rankAtStalk Y hn p).symm

end TauCeti.FiberFunctor
