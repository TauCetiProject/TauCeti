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

Let `C` be a `k`-linear braided monoidal category, `R` a commutative `k`-algebra and
`F : C ⥤ ModuleCat R` a `k`-linear braided monoidal functor, for instance the underlying functor of
a fiber functor (`TauCeti.FiberFunctor`). Let `X` be an object of `C` with a right dual `Y`. Then
`F X` has a dual, so it is finite projective. A braided monoidal functor preserves traces. So if the
trace of an endomorphism `f` of `X` is the scalar `c : k`, then the trace of the endomorphism `F f`
of `F X` is the image of `c` in `R` (`CategoryTheory.Functor.projectiveTrace_map`). For `f = 𝟙 X`
this says that the categorical dimension of `X`, a scalar of `k`, is the image of the rank of `F X`
at every prime of `R` (`CategoryTheory.Functor.eq_natCast_rankAtStalk`). The rank is a locally
constant function on the spectrum of `R` (`Module.isLocallyConstant_rankAtStalk`). Neither exactness
of `F` nor kernels and cokernels in `C` are needed.

It follows that, when `C` has such a functor over some nonzero `R`, the dimension of every
dualizable object with scalar dimension is a natural number in `k`
(`CategoryTheory.Functor.exists_natCast_eq`,
`CategoryTheory.Functor.exists_braidedDim_eq_natCast_smul`). In characteristic zero the rank of
`F X` is moreover constant and does not depend on `F`
(`CategoryTheory.Functor.rankAtStalk_obj_eq`). In particular the dimensions of the objects of a
Tannakian category are natural numbers, which is the necessity of Deligne's criterion. For example
super vector spaces have no fiber functor over a nonzero ring in characteristic zero, because the
odd line has dimension `-1`.

## References

* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87
  (1990), 7.1.
* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §1.
-/

public section

open CategoryTheory MonoidalCategory Module

universe w v₁ u u₁

namespace CategoryTheory.Functor

open TauCeti

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {R : Type u} [CommRing R] [Algebra k R] (F : C ⥤ ModuleCat.{u} R) [F.Braided] [F.Linear k]
  {X : C} (Y : C) [ExactPairing X Y]

/-- **Module-valued tensor functors preserve traces**: if the categorical trace of `f : X ⟶ X` is
the scalar `c : k`, the trace of the endomorphism `F f` of the finite projective module `F X` is the
image of `c`. The module is finite projective because `X` has a dual
(`ModuleCat.finite_projective_of_hasRightDual`); this is assumed here to state the trace. -/
theorem projectiveTrace_map [Module.Finite R (F.obj X)] [Module.Projective R (F.obj X)] {f : X ⟶ X}
    {c : k} (hc : braidedTrace Y f = c • 𝟙 (𝟙_ C)) :
    LinearMap.projectiveTrace R (F.obj X) (F.map f).hom = algebraMap k R c := by
  let := F.mapExactPairing X Y
  -- `k` acts on the morphisms of `ModuleCat R` through `algebraMap k R`, by definition.
  have hs : F.map (c • 𝟙 (𝟙_ C)) = algebraMap k R c • F.map (𝟙 (𝟙_ C)) := F.map_smul c _
  -- Read the trace of `F f` through the unit comparison of `F`.
  have h : braidedTrace (F.obj Y) (F.map f) = algebraMap k R c • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
    have h := F.map_braidedTrace Y (F.obj Y) f
    rw [hc, hs, F.map_id] at h
    rw [← cancel_mono (LaxMonoidal.ε F), ← cancel_epi (OplaxMonoidal.η F), ← h, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Monoidal.η_ε]
  rw [← LinearMap.projectiveTrace_eq_categoricalTrace (Y := F.obj Y), ← braidedTrace_def, h,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [smul_eq_mul, mul_one]

/-- **The rank of a module-valued tensor functor is the categorical dimension**: if the dimension of
`X` is the scalar `c : k`, then `c` is the image in `k` of the rank of `F X` at every prime of
`R`. -/
theorem eq_natCast_rankAtStalk {c : k} (hc : braidedDim X Y = c • 𝟙 (𝟙_ C)) (p : PrimeSpectrum R) :
    c = rankAtStalk (F.obj X) p := by
  let : HasRightDual (F.obj X) := { rightDual := F.obj Y, exact := F.mapExactPairing X Y }
  have ⟨_, _⟩ := ModuleCat.finite_projective_of_hasRightDual (F.obj X)
  -- The field `k` embeds into the localization of `R` at `p`, where the rank is the trace of `𝟙`.
  apply ((algebraMap R (Localization.AtPrime p.asIdeal)).comp (algebraMap k R)).injective
  rw [map_natCast, ← LinearMap.algebraMap_projectiveTrace_id p, RingHom.comp_apply,
    ← F.projectiveTrace_map Y ((braidedTrace_id X Y).trans hc), F.map_id, ModuleCat.hom_id]

include F in
/-- **Dimensions are natural numbers** in the presence of a braided `k`-linear functor to modules
over a nonzero ring: if the dimension of `X` is the scalar `c : k`, then `c` is a natural number. -/
theorem exists_natCast_eq [Nontrivial R] {c : k} (hc : braidedDim X Y = c • 𝟙 (𝟙_ C)) :
    ∃ n : ℕ, (n : k) = c :=
  let p : PrimeSpectrum R := Classical.arbitrary _
  ⟨_, (F.eq_natCast_rankAtStalk Y hc p).symm⟩

include F in
/-- **Necessity of Deligne's dimension criterion**: if every endomorphism of the unit of `C` is a
scalar and `C` has a braided `k`-linear functor to modules over a nonzero ring, for instance a fiber
functor, then the dimension of every object with a right dual is a natural number. -/
theorem exists_braidedDim_eq_natCast_smul [Nontrivial R]
    (hC : Function.Surjective (algebraMap k (End (𝟙_ C)))) :
    ∃ n : ℕ, braidedDim X Y = (n : k) • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective hC (braidedDim X Y)
  obtain ⟨n, rfl⟩ := F.exists_natCast_eq Y hc.symm
  exact ⟨n, hc.symm⟩

/-- In characteristic zero, an object whose dimension is the natural number `n` has constant rank
`n` under every braided `k`-linear functor to modules. -/
theorem rankAtStalk_obj_eq [CharZero k] {n : ℕ} (hn : braidedDim X Y = (n : k) • 𝟙 (𝟙_ C)) :
    rankAtStalk (R := R) (F.obj X) = n :=
  funext fun p ↦ Nat.cast_injective (R := k) (F.eq_natCast_rankAtStalk Y hn p).symm

end CategoryTheory.Functor

namespace TauCeti.FiberFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {R : Type u} [CommRing R] [Algebra k R]
  (ω : FiberFunctor k C R) {X : C} (Y : C) [ExactPairing X Y]

-- These results apply to the underlying functor of a fiber functor.
example {f : X ⟶ X} {c : k} (hc : braidedTrace Y f = c • 𝟙 (𝟙_ C)) :
    LinearMap.projectiveTrace R (ω.obj X) (ω.map f).hom = algebraMap k R c :=
  ω.toFunctor.projectiveTrace_map Y hc

example {c : k} (hc : braidedDim X Y = c • 𝟙 (𝟙_ C)) (p : PrimeSpectrum R) :
    c = rankAtStalk (ω.obj X) p :=
  ω.toFunctor.eq_natCast_rankAtStalk Y hc p

end TauCeti.FiberFunctor
