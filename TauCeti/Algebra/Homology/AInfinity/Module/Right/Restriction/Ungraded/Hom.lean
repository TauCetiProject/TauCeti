/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Ungraded

/-!
# Restriction of morphisms of ungraded `A∞` right modules along algebra homomorphisms

Let `e : A →ₐ[R] A'` be a homomorphism of algebras intertwining linear maps `d` on `A` and `d'` on
`A'`. Ungraded `A∞` right modules over `(A', d')` restrict to `(A, d)` along `e`
(`TauCeti.UngradedAInfinityRightModule.restrictScalars`), and so do their morphisms and the
homotopies between them: the components of the restriction of `f` are
`f_{n+1}(m, e a₁, …, e aₙ)`. Restriction preserves identities, composites and strict unitality, so
it carries homotopy equivalences to homotopy equivalences.

As for the restriction of morphisms to submodules
(`TauCeti.UngradedAInfinityRightModuleHom.restrict`), the source and target of the restricted
morphism are any modules over `(A, d)` with the operations `m_{n+1}(m, e a₁, …, e aₙ)`, not
necessarily given as `TauCeti.UngradedAInfinityRightModule.restrictScalars`.

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.restrictScalars`: the restriction of a morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictScalars`: the restriction of a homotopy.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictScalarsComp`: the restriction of a
  homotopy out of a composite, as a homotopy out of the composite of the restrictions.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.restrictScalars_id` and
  `TauCeti.UngradedAInfinityRightModuleHom.restrictScalars_comp`: restriction preserves identities
  and composites.
* `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.restrictScalars` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.restrictScalars`: restriction
  preserves strict unitality.
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

variable {R A A' M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {d : A →ₗ[R] A} {d' : A' →ₗ[R] A'} {Mm : UngradedAInfinityRightModule d' M}
  {Mm' : UngradedAInfinityRightModule d' M'} {Mm'' : UngradedAInfinityRightModule d' M''}
  {Nm : UngradedAInfinityRightModule d M} {Nm' : UngradedAInfinityRightModule d M'}
  {Nm'' : UngradedAInfinityRightModule d M''} {e : A →ₐ[R] A'} (he : ∀ a, d' (e a) = e (d a))
  (hNm : ∀ n (a : Fin n → A), Nm.act n a = Mm.act n fun l => e (a l))
  (hNm' : ∀ n (a : Fin n → A), Nm'.act n a = Mm'.act n fun l => e (a l))
  (hNm'' : ∀ n (a : Fin n → A), Nm''.act n a = Mm''.act n fun l => e (a l))

include he hNm hNm' in
/-- The relation of length `n` of a family read along `e` is the relation of the family on the
images of the inputs. -/
private theorem relation_compLinearMap
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A') (M →ₗ[R] M')) (n : ℕ)
    (a : Fin n → A) (m : M) :
    relation Nm Nm' (fun n => (F n).compLinearMap fun _ => e.toLinearMap) n a m =
      relation Mm Mm' F n (fun l => e (a l)) m := by
  rw [relation_apply, relation_apply, ungradedStasheffDiff_compLinearMap F e he,
    ungradedStasheffMul_compLinearMap]
  simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, hNm, hNm']

/-- **Restriction of scalars of a morphism.** Let `N` and `N'` be modules over `(A, d)` whose
operations are those of modules `M` and `M'` over `(A', d')` on the images of the inputs under an
algebra homomorphism `e : A →ₐ[R] A'` with `d' ∘ e = e ∘ d`. A morphism `f` from `M` to `M'` is a
morphism from `N` to `N'` with the components `f_{n+1}(m, e a₁, …, e aₙ)`. -/
noncomputable def restrictScalars (f : UngradedAInfinityRightModuleHom Mm Mm') :
    UngradedAInfinityRightModuleHom Nm Nm' where
  map n := (f.map n).compLinearMap fun _ => e.toLinearMap
  stasheff n a m := (relation_apply Nm Nm'
      (fun n => (f.map n).compLinearMap fun _ => e.toLinearMap) n a m).symm.trans <| by
    rw [relation_compLinearMap he hNm hNm', relation_eq_zero, zero_apply,
      LinearMap.zero_apply]

/-- The component `f_{n+1}(·, a₁, …, aₙ)` of the restriction of `f` is `f_{n+1}(·, e a₁, …, e aₙ)`.
-/
@[simp]
theorem restrictScalars_map_apply (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ)
    (a : Fin n → A) : (f.restrictScalars he hNm hNm').map n a = f.map n fun l => e (a l) :=
  (rfl)

/-- The restriction of the identity morphism is the identity morphism. -/
@[simp]
theorem restrictScalars_id [CharP R 2] : (id Mm).restrictScalars he hNm hNm = id Nm := by
  ext n a m
  cases n <;> simp

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrictScalars_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') :
    (g.comp f).restrictScalars he hNm hNm'' =
      (g.restrictScalars he hNm' hNm'').comp (f.restrictScalars he hNm hNm') := by
  ext n a m
  simp [comp_map_apply]

/-- The restriction along `e` of a morphism strictly unital for the images `e (ι s)` is strictly
unital for `ι`. -/
theorem IsStrictlyUnital.restrictScalars {S : Type*} {ι : S → A}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital fun s => e (ι s)) :
    (f.restrictScalars he hNm hNm').IsStrictlyUnital ι :=
  isStrictlyUnital_iff.2 fun n a i s hi => by
    rw [restrictScalars_map_apply]
    exact hf.map_eq_zero (i := i) (s := s) (by rw [hi])

namespace Homotopy

variable {f g : UngradedAInfinityRightModuleHom Mm Mm'}

/-- **Restriction of scalars of a homotopy.** The components `h_{n+1}(m, e a₁, …, e aₙ)` of a
homotopy between `f` and `g` form a homotopy between their restrictions along `e`
(`TauCeti.UngradedAInfinityRightModuleHom.restrictScalars`). -/
noncomputable def restrictScalars (H : Homotopy f g) :
    Homotopy (f.restrictScalars he hNm hNm') (g.restrictScalars he hNm hNm') where
  map n := (H.map n).compLinearMap fun _ => e.toLinearMap
  stasheff n a m := (relation_apply Nm Nm'
      (fun n => (H.map n).compLinearMap fun _ => e.toLinearMap) n a m).symm.trans <| by
    rw [relation_compLinearMap he hNm hNm', H.relation_eq, _root_.add_apply,
      LinearMap.add_apply, restrictScalars_map_apply, restrictScalars_map_apply]

/-- The component `h_{n+1}(·, a₁, …, aₙ)` of the restriction of `H` is `h_{n+1}(·, e a₁, …, e aₙ)`.
-/
@[simp]
theorem restrictScalars_map_apply (H : Homotopy f g) (n : ℕ) (a : Fin n → A) :
    (H.restrictScalars he hNm hNm').map n a = H.map n fun l => e (a l) :=
  (rfl)

/-- The restriction along `e` of a homotopy strictly unital for the images `e (ι s)` is strictly
unital for `ι`. -/
theorem IsStrictlyUnital.restrictScalars {S : Type*} {ι : S → A} {H : Homotopy f g}
    (hH : H.IsStrictlyUnital fun s => e (ι s)) :
    (H.restrictScalars he hNm hNm').IsStrictlyUnital ι :=
  isStrictlyUnital_iff.2 fun n a i s hi => by
    rw [restrictScalars_map_apply]
    exact hH.map_eq_zero (i := i) (s := s) (by rw [hi])

/-- **Restriction of scalars of a homotopy out of a composite**: a homotopy between `g ∘ f` and `k`
restricts to a homotopy between the composite of the restrictions of `f` and `g` and the restriction
of `k` (`TauCeti.UngradedAInfinityRightModuleHom.restrictScalars_comp`). -/
noncomputable def restrictScalarsComp [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {k : UngradedAInfinityRightModuleHom Mm Mm''}
    (H : Homotopy (g.comp f) k) :
    Homotopy ((g.restrictScalars he hNm' hNm'').comp (f.restrictScalars he hNm hNm'))
      (k.restrictScalars he hNm hNm'') :=
  (ofEq (restrictScalars_comp he hNm hNm' hNm'' g f).symm).trans (H.restrictScalars he hNm hNm'')

/-- The components of the restriction of a homotopy out of a composite. -/
@[simp]
theorem restrictScalarsComp_map_apply [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {k : UngradedAInfinityRightModuleHom Mm Mm''}
    (H : Homotopy (g.comp f) k) (n : ℕ) (a : Fin n → A) :
    (H.restrictScalarsComp he hNm hNm' hNm'').map n a = H.map n fun l => e (a l) := by
  simp [restrictScalarsComp]

end Homotopy

end UngradedAInfinityRightModuleHom

end TauCeti
