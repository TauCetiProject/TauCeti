/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.WithAbs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport

/-!
# Galois action on adeles

A field isomorphism transports finite and infinite adeles by restriction of places and the
induced maps of completions. The resulting ring equivalences are continuous in both directions
and commute with the diagonal embeddings. Their composition laws give the Galois action on the
finite adele ring and on the full adele ring, with the discrete topology on the finite automorphism
group; the former is the finite component of the latter. For automorphisms of `L` over `K`, the
action on the finite adeles of `L` is by automorphisms of `K`-algebras
(`TauCeti.GlobalNumberFields.finiteAdeleGaloisActionAlgEquiv`). Transport of finite adeles preserves
the integral finite adeles (`TauCeti.GlobalNumberFields.finiteAdeleEquiv_mem_integralAdeles_iff`),
inducing `TauCeti.GlobalNumberFields.integralAdeleEquiv` on `integralAdeles`. Transport along
isomorphisms `K ≃+* K'` and `L ≃+* L'` compatible with `K → L` and `K' → L'` commutes with the
extension of adeles (`TauCeti.GlobalNumberFields.adeleEquiv_adeleExtension`,
`TauCeti.GlobalNumberFields.finiteAdeleEquiv_finiteAdeleExtension`), and so with evaluating
polynomials over the finite adeles of `K` at finite adeles of `L`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv_aeval`).

Place by place, a field isomorphism `e : K ≃+* L` carries a finite place `w` of `K` to the finite
place `e w` of `L`, the unique finite place with `|e x|_{e w} = |x|_w` for `x ∈ K`
(`RingEquiv.eq_equivOfRingEquiv_iff`). The component at
`e w` of the transport of a finite adele `a` is the image of `a_w` under the isomorphism
`K_w ≃ L_{e w}` extending `e`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr`). In particular,
transport carries the indicator of a set `S` of finite places to the indicator of the set of the
places `e w` for `w ∈ S` (`TauCeti.GlobalNumberFields.finiteAdeleEquiv_indicatorOne`), commutes
with the diagonal embedding of units
(`TauCeti.GlobalNumberFields.unitsMap_finiteAdeleEquiv_unitEmbedding`), and transports single-place
finite ideles and finite adeles via `adicCompletionCongr`
(`TauCeti.GlobalNumberFields.unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion`,
`TauCeti.GlobalNumberFields.finiteAdeleEquiv_single`), and likewise elements of `GL_ι(𝔸ᶠ)`
supported at a single place
(`IsDedekindDomain.FiniteAdeleRing.map_finiteAdeleEquiv_ofAdicCompletionGL`). At a place `u` fixed
by an automorphism `σ` of `L`, the component at `u` of the transport along `σ ^ i` is the `i`-th
power of the action of `σ` on `L_u`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv_pow_apply_of_valuation_eq`).
An automorphism of `L` over `K` preserves the place of `K` below a place of `L`
(`IsDedekindDomain.HeightOneSpectrum.under_equivOfRingEquiv_mapRingEquiv`), so its transport fixes
the indicator of the places above a set of places of `K`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv_indicatorOne_primesAbove`).

At the infinite places the components of the transport are likewise given by the isomorphisms of
completions that extend `e` (`TauCeti.GlobalNumberFields.infiniteAdeleEquiv_apply_eq_congr`).

The construction uses `finiteAdeleExtension` and `infiniteAdeleExtension` with the algebra
structure induced by the field isomorphism (for the finite adeles,
`TauCeti.GlobalNumberFields.finiteAdeleEquiv_toRingHom_eq_finiteAdeleExtension`). In particular, it
preserves the restricted-product condition, rather than merely permuting the ambient unrestricted
product.

## References

* Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L]

private noncomputable def infiniteMap (e : K ≃+* L) :
    InfiniteAdeleRing K →+* InfiniteAdeleRing L :=
  letI := e.toRingHom.toAlgebra
  infiniteAdeleExtension K L

private theorem continuous_infiniteMap (e : K ≃+* L) : Continuous (infiniteMap K L e) := by
  let := e.toRingHom.toAlgebra
  exact continuous_infiniteAdeleExtension K L

private theorem infiniteMap_algebraMap (e : K ≃+* L) (x : K) :
    infiniteMap K L e (algebraMap K _ x) = algebraMap L _ (e x) := by
  let := e.toRingHom.toAlgebra
  exact infiniteAdeleExtension_algebraMap K L x

private theorem infiniteMap_comp (M : Type*) [Field M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (infiniteMap L M f).comp (infiniteMap K L e) = infiniteMap K M (e.trans f) := by
  let := e.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  let := (e.trans f).toRingHom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact infiniteAdeleExtension_comp K L M

private theorem infiniteMap_refl : infiniteMap K K (RingEquiv.refl K) = RingHom.id _ :=
  infiniteAdeleExtension_self K

/-- The transport of infinite adeles along a field isomorphism. The component at `w` uses the
completion map from the place obtained by pulling `w` back along the isomorphism. -/
noncomputable def infiniteAdeleEquiv (e : K ≃+* L) :
    InfiniteAdeleRing K ≃+* InfiniteAdeleRing L :=
  RingEquiv.ofRingHom (infiniteMap K L e) (infiniteMap L K e.symm)
    (by rw [infiniteMap_comp, RingEquiv.symm_trans_self, infiniteMap_refl])
    (by rw [infiniteMap_comp, RingEquiv.self_trans_symm, infiniteMap_refl])

/-- Transport of infinite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleEquiv (e : K ≃+* L) : Continuous (infiniteAdeleEquiv K L e) :=
  continuous_infiniteMap K L e

/-- Transport of infinite adeles commutes with the diagonal field embeddings. -/
@[simp]
theorem infiniteAdeleEquiv_algebraMap (e : K ≃+* L) (x : K) :
    infiniteAdeleEquiv K L e (algebraMap K _ x) = algebraMap L _ (e x) :=
  infiniteMap_algebraMap K L e x

/-- The inverse transport of infinite adeles is transport along the inverse field isomorphism. -/
@[simp]
theorem infiniteAdeleEquiv_symm (e : K ≃+* L) :
    (infiniteAdeleEquiv K L e).symm = infiniteAdeleEquiv L K e.symm :=
  (rfl)

/-- The placewise formula for transport of infinite adeles. The local map uses the algebra
structure induced by `e`, not any pre-existing algebra structure on `L` over `K`. -/
@[simp]
theorem infiniteAdeleEquiv_apply (e : K ≃+* L) (a : InfiniteAdeleRing K)
    (w : InfinitePlace L) :
    letI := e.toRingHom.toAlgebra
    infiniteAdeleEquiv K L e a w =
      AbsoluteValue.Completion.map (w.comap (algebraMap K L)).val w.val
        (a (w.comap (algebraMap K L))) := by
  let := e.toRingHom.toAlgebra
  exact infiniteAdeleExtension_apply a w

variable {K L} in
/-- **Transport of infinite adeles at a place.** If the field isomorphism `e : K ≃+* L` carries the
absolute value of `w` to that of `w'`, then the component at `w'` of the transport of an infinite
adele `a` is the image of its component `a_w` under the isomorphism `K_w ≃ L_{w'}` extending `e`. -/
theorem infiniteAdeleEquiv_apply_eq_congr (e : K ≃+* L) {w : InfinitePlace K}
    {w' : InfinitePlace L} (h : ∀ x, w' (e x) = w x) (a : InfiniteAdeleRing K) :
    infiniteAdeleEquiv K L e a w' = AbsoluteValue.Completion.congr e h (a w) := by
  let := e.toRingHom.toAlgebra
  have he (x : K) : algebraMap K L x = e x := by
    rw [RingHom.algebraMap_toAlgebra, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  obtain rfl : w = w'.comap (algebraMap K L) := InfinitePlace.ext _ _ fun x ↦ by
    rw [InfinitePlace.comap_apply, he, h]
  -- The map of completions is continuous and extends `e`.
  refine (infiniteAdeleEquiv_apply K L e a w').trans <| congr_fun
    (AbsoluteValue.Completion.eq_congr_of_continuous h (f := AbsoluteValue.Completion.map
      (w'.comap (algebraMap K L)).val w'.val) (AbsoluteValue.Completion.continuous_map _ _)
      fun x ↦ ?_) _
  have hx := (infiniteAdeleEquiv_apply K L e (algebraMap K _ x) w').symm.trans
    (congr_fun (infiniteAdeleEquiv_algebraMap K L e x) w')
  simpa only [InfiniteAdeleRing.algebraMap_apply,
    ← InfinitePlace.Completion.algebraMap_apply_eq_coe] using hx

/-- Transport of infinite adeles along the identity field isomorphism is the identity. -/
@[simp]
theorem infiniteAdeleEquiv_refl :
    infiniteAdeleEquiv K K (RingEquiv.refl K) = RingEquiv.refl _ := by
  ext a : 1
  exact RingHom.congr_fun (infiniteMap_refl K) a

/-- Transport of infinite adeles respects composition of field isomorphisms. -/
@[simp]
theorem infiniteAdeleEquiv_trans (M : Type*) [Field M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (infiniteAdeleEquiv K L e).trans (infiniteAdeleEquiv L M f) =
      infiniteAdeleEquiv K M (e.trans f) := by
  ext a : 1
  exact RingHom.congr_fun (infiniteMap_comp K L M e f) a

section InfiniteGalois

variable [Algebra K L]

/-- The action of the field automorphism group on infinite adeles, by ring automorphisms. It is
the infinite component of `adeleGaloisAction` (`adeleGaloisAction_fst`). -/
noncomputable def infiniteAdeleGaloisAction :
    (L ≃ₐ[K] L) →* (InfiniteAdeleRing L ≃+* InfiniteAdeleRing L) where
  toFun σ := infiniteAdeleEquiv L L σ.toRingEquiv
  map_one' := infiniteAdeleEquiv_refl L
  map_mul' σ τ := by
    ext a : 1
    exact (RingEquiv.congr_fun
      (infiniteAdeleEquiv_trans L L L τ.toRingEquiv σ.toRingEquiv) a).symm

/-- Evaluation of the Galois action on infinite adeles uses transport along the underlying field
automorphism. -/
theorem infiniteAdeleGaloisAction_apply (σ : L ≃ₐ[K] L) (a : InfiniteAdeleRing L) :
    infiniteAdeleGaloisAction K L σ a = infiniteAdeleEquiv L L σ.toRingEquiv a :=
  (rfl)

/-- The Galois action on infinite adeles extends the action on the diagonally embedded number
field. -/
@[simp]
theorem infiniteAdeleGaloisAction_algebraMap (σ : L ≃ₐ[K] L) (x : L) :
    infiniteAdeleGaloisAction K L σ (algebraMap L _ x) = algebraMap L _ (σ x) :=
  infiniteAdeleEquiv_algebraMap L L σ.toRingEquiv x

end InfiniteGalois

section Equiv

variable [NumberField K] [NumberField L]

private noncomputable def finiteMap (e : K ≃+* L) :
    FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 L) L := by
  letI := e.toRingHom.toAlgebra
  exact finiteAdeleExtension (𝓞 K) K (𝓞 L) L

private theorem continuous_finiteMap (e : K ≃+* L) : Continuous (finiteMap K L e) := by
  let := e.toRingHom.toAlgebra
  exact continuous_finiteAdeleExtension (𝓞 K) K (𝓞 L) L

private theorem finiteMap_algebraMap (e : K ≃+* L) (x : K) :
    finiteMap K L e (algebraMap K _ x) = algebraMap L _ (e x) := by
  let := e.toRingHom.toAlgebra
  exact finiteAdeleExtension_algebraMap (𝓞 K) K (𝓞 L) L x

private theorem finiteMap_comp (M : Type*) [Field M] [NumberField M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (finiteMap L M f).comp (finiteMap K L e) = finiteMap K M (e.trans f) := by
  let := (e.trans f).toRingHom.toAlgebra
  apply eq_finiteAdeleExtension_of_continuous (𝓞 K) K (𝓞 M) M
    ((continuous_finiteMap L M f).comp (continuous_finiteMap K L e))
  intro x
  simp only [RingHom.comp_apply, finiteMap_algebraMap]
  rfl

private theorem finiteMap_refl : finiteMap K K (RingEquiv.refl K) = RingHom.id _ :=
  finiteAdeleExtension_self (𝓞 K) K

/-- The transport of finite adeles along a field isomorphism, including preservation of
integrality at all but finitely many places. -/
noncomputable def finiteAdeleEquiv (e : K ≃+* L) :
    FiniteAdeleRing (𝓞 K) K ≃+* FiniteAdeleRing (𝓞 L) L :=
  RingEquiv.ofRingHom (finiteMap K L e) (finiteMap L K e.symm)
    (by rw [finiteMap_comp, RingEquiv.symm_trans_self, finiteMap_refl])
    (by rw [finiteMap_comp, RingEquiv.self_trans_symm, finiteMap_refl])

/-- Transport of finite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdeleEquiv (e : K ≃+* L) : Continuous (finiteAdeleEquiv K L e) :=
  continuous_finiteMap K L e

/-- Transport of finite adeles commutes with the diagonal field embeddings. -/
@[simp]
theorem finiteAdeleEquiv_algebraMap (e : K ≃+* L) (x : K) :
    finiteAdeleEquiv K L e (algebraMap K _ x) = algebraMap L _ (e x) :=
  finiteMap_algebraMap K L e x

/-- **Transport is the adelic extension along the isomorphism.** With the algebra structure
`e.toRingHom.toAlgebra`, the forward ring homomorphism of `finiteAdeleEquiv K L e` is
`finiteAdeleExtension (𝓞 K) K (𝓞 L) L`. -/
theorem finiteAdeleEquiv_toRingHom_eq_finiteAdeleExtension (e : K ≃+* L) :
    letI := e.toRingHom.toAlgebra
    (finiteAdeleEquiv K L e : FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 L) L) =
      finiteAdeleExtension (𝓞 K) K (𝓞 L) L :=
  -- The forward map of `finiteAdeleEquiv` is `finiteMap`, defined as this extension; `(rfl)`
  -- proves it inside this module without exposing `finiteMap`.
  (rfl)

/-- The inverse transport of finite adeles is transport along the inverse field isomorphism. -/
@[simp]
theorem finiteAdeleEquiv_symm (e : K ≃+* L) :
    (finiteAdeleEquiv K L e).symm = finiteAdeleEquiv L K e.symm :=
  (rfl)

/-- The placewise formula for transport of finite adeles. The prime below `w` is its comap
under the induced isomorphism of rings of integers. -/
@[simp]
theorem finiteAdeleEquiv_apply (e : K ≃+* L) (a : FiniteAdeleRing (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 L)) :
    letI := e.toRingHom.toAlgebra
    finiteAdeleEquiv K L e a w =
      HeightOneSpectrum.adicCompletionExtension K L (w.under (𝓞 K)) w (a (w.under (𝓞 K))) := by
  let := e.toRingHom.toAlgebra
  exact finiteAdeleExtension_apply a w

/-- Transport of finite adeles along the identity field isomorphism is the identity. -/
@[simp]
theorem finiteAdeleEquiv_refl :
    finiteAdeleEquiv K K (RingEquiv.refl K) = RingEquiv.refl _ := by
  ext a : 1
  exact RingHom.congr_fun (finiteMap_refl K) a

/-- Transport of finite adeles respects composition of field isomorphisms. -/
@[simp]
theorem finiteAdeleEquiv_trans (M : Type*) [Field M] [NumberField M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (finiteAdeleEquiv K L e).trans (finiteAdeleEquiv L M f) =
      finiteAdeleEquiv K M (e.trans f) := by
  ext a : 1
  exact RingHom.congr_fun (finiteMap_comp K L M e f) a

variable {K L} in
/-- Transport of finite adeles along a field isomorphism carries integral finite adeles to
integral finite adeles. -/
theorem finiteAdeleEquiv_mem_integralAdeles (e : K ≃+* L) {x : FiniteAdeleRing (𝓞 K) K}
    (hx : x ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    finiteAdeleEquiv K L e x ∈ FiniteAdeleRing.integralAdeles (𝓞 L) L := by
  -- The transport is continuous, the integral finite adeles are closed, and `𝓞_K` is dense in
  -- them, so it suffices to treat the diagonal image of `𝓞_K`, which lands in `𝓞_L`.
  have h_closed : IsClosed {y : FiniteAdeleRing.integralAdeles (𝓞 K) K |
      finiteAdeleEquiv K L e y ∈ FiniteAdeleRing.integralAdeles (𝓞 L) L} :=
    (FiniteAdeleRing.isClosed_integralAdeles (𝓞 L) L).preimage
      ((continuous_finiteAdeleEquiv K L e).comp continuous_subtypeVal)
  refine (FiniteAdeleRing.denseRange_algebraMap_integralAdeles (𝓞 K) K).induction_on
    (p := fun y : FiniteAdeleRing.integralAdeles (𝓞 K) K ↦
      finiteAdeleEquiv K L e y ∈ FiniteAdeleRing.integralAdeles (𝓞 L) L) ⟨x, hx⟩ h_closed
      fun r ↦ ?_
  have hr : IsIntegral ℤ (e r) := (RingOfIntegers.isIntegral_coe r).map e.toRingHom.toIntAlgHom
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply (𝓞 K) K,
    finiteAdeleEquiv_algebraMap]
  exact (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 L) (e r)).2 ⟨⟨e r, hr⟩, rfl⟩

variable {K L} in
/-- Transport of finite adeles along a field isomorphism preserves integrality. It takes priority
over the place-by-place unfolding `IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles` as a `simp`
lemma. -/
@[simp high]
theorem finiteAdeleEquiv_mem_integralAdeles_iff (e : K ≃+* L) {x : FiniteAdeleRing (𝓞 K) K} :
    finiteAdeleEquiv K L e x ∈ FiniteAdeleRing.integralAdeles (𝓞 L) L ↔
      x ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  refine ⟨fun hx ↦ ?_, finiteAdeleEquiv_mem_integralAdeles e⟩
  simpa [← finiteAdeleEquiv_symm] using finiteAdeleEquiv_mem_integralAdeles e.symm hx

/-- The ring equivalence on integral finite adeles induced by a field isomorphism `e : K ≃+* L`. -/
noncomputable def integralAdeleEquiv (e : K ≃+* L) :
    FiniteAdeleRing.integralAdeles (𝓞 K) K ≃+* FiniteAdeleRing.integralAdeles (𝓞 L) L :=
  (finiteAdeleEquiv K L e).restrict _ _ fun _ ↦ (finiteAdeleEquiv_mem_integralAdeles_iff e).symm

/-- The underlying finite adele of `integralAdeleEquiv K L e x` is `finiteAdeleEquiv K L e x`. -/
@[simp]
theorem coe_integralAdeleEquiv (e : K ≃+* L) (x : FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    (integralAdeleEquiv K L e x : FiniteAdeleRing (𝓞 L) L) = finiteAdeleEquiv K L e x.val :=
  (rfl)

/-- The inverse transport of integral finite adeles is transport along the inverse field
isomorphism. -/
@[simp]
theorem integralAdeleEquiv_symm (e : K ≃+* L) :
    (integralAdeleEquiv K L e).symm = integralAdeleEquiv L K e.symm := by
  ext x : 1
  exact Subtype.ext (RingEquiv.congr_fun (finiteAdeleEquiv_symm K L e) x.val)

/-- Transport of integral finite adeles along the identity field isomorphism is the identity. -/
@[simp]
theorem integralAdeleEquiv_refl :
    integralAdeleEquiv K K (RingEquiv.refl K) = RingEquiv.refl _ := by
  ext x : 1
  exact Subtype.ext (RingEquiv.congr_fun (finiteAdeleEquiv_refl K) x.val)

/-- Transport of integral finite adeles respects composition of field isomorphisms. -/
@[simp]
theorem integralAdeleEquiv_trans (M : Type*) [Field M] [NumberField M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (integralAdeleEquiv K L e).trans (integralAdeleEquiv L M f) =
      integralAdeleEquiv K M (e.trans f) := by
  ext x : 1
  exact Subtype.ext (RingEquiv.congr_fun (finiteAdeleEquiv_trans K L M e f) x.val)

/-- Transport of integral finite adeles commutes with the diagonal embeddings of rings of
integers. -/
@[simp]
theorem integralAdeleEquiv_algebraMap (e : K ≃+* L) (y : 𝓞 K) :
    integralAdeleEquiv K L e (algebraMap (𝓞 K) _ y) =
      algebraMap (𝓞 L) _ (RingOfIntegers.mapRingEquiv e y) := by
  apply Subtype.ext
  rw [coe_integralAdeleEquiv, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 L) L,
    finiteAdeleEquiv_algebraMap]
  -- `RingOfIntegers.mapRingEquiv e y` has underlying field element `e y` by definition.
  rfl

variable {K L} in
/-- **Transport of finite adeles at a place.** If the field isomorphism `e : K ≃+* L` carries the
`w`-adic valuation to the `w'`-adic valuation, `|e x|_{w'} = |x|_w` for `x ∈ K` (that is, `w'` is
the image of `w`, `RingEquiv.eq_equivOfRingEquiv_iff`),
then the component at `w'` of the transport of a finite adele `a` is the image of its component
`a_w` under the isomorphism `K_w ≃ L_{w'}` extending `e`. -/
theorem finiteAdeleEquiv_apply_eq_adicCompletionCongr (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {w' : HeightOneSpectrum (𝓞 L)}
    (hw : ∀ x, w'.valuation L (e x) = w.valuation K x) (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleEquiv K L e a w' = HeightOneSpectrum.adicCompletionCongr w w' e hw (a w) := by
  -- Both sides are continuous in `a` and agree on the dense image of `K`.
  have hl : Continuous fun a ↦ FiniteAdeleRing.proj L w' (finiteAdeleEquiv K L e a) :=
    (FiniteAdeleRing.proj L w').continuous.comp (continuous_finiteAdeleEquiv K L e)
  have hr : Continuous fun a ↦
      HeightOneSpectrum.adicCompletionCongr w w' e hw (FiniteAdeleRing.proj K w a) :=
    (HeightOneSpectrum.continuous_adicCompletionCongr hw).comp
      (FiniteAdeleRing.proj K w).continuous
  have h := congr_fun ((FiniteAdeleRing.denseRange_algebraMap (𝓞 K) K).equalizer hl hr
    (funext fun x ↦ ?_)) a
  · simpa only [FiniteAdeleRing.proj_apply] using h
  simp only [Function.comp_apply, finiteAdeleEquiv_algebraMap, AlgHomClass.commutes,
    HeightOneSpectrum.adicCompletionCongr_algebraMap]

variable {K L} in
/-- **Transport of the indicator of a set of places.** Transporting the indicator of a set `S` of
finite places of `K` along `e : K ≃+* L` gives the indicator of the set of the places `e w` of `L`
for `w ∈ S`. -/
theorem finiteAdeleEquiv_indicatorOne (e : K ≃+* L) (S : Set (HeightOneSpectrum (𝓞 K))) :
    finiteAdeleEquiv K L e (FiniteAdeleRing.indicatorOne S) =
      FiniteAdeleRing.indicatorOne
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' S) := by
  classical
  refine FiniteAdeleRing.ext L fun w' ↦ ?_
  obtain ⟨w, rfl⟩ :=
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).surjective w'
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr e (e.valuation_equivOfRingEquiv w),
    FiniteAdeleRing.indicatorOne_apply, FiniteAdeleRing.indicatorOne_apply,
    (Equiv.injective _).mem_set_image]
  split_ifs <;> simp

variable {K L} in
/-- Transport of finite ideles along `e : K ≃+* L` commutes with the diagonal embedding of units
`Kˣ → 𝔸ᶠ[K]ˣ`. -/
theorem unitsMap_finiteAdeleEquiv_unitEmbedding (e : K ≃+* L) (x : Kˣ) :
    Units.map (finiteAdeleEquiv K L e).toMonoidHom (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) =
      FiniteAdeleRing.unitEmbedding (𝓞 L) L (Units.map e.toMonoidHom x) := by
  apply Units.ext
  simp [FiniteAdeleRing.unitEmbedding_apply, finiteAdeleEquiv_algebraMap]

variable {K L} in
/-- A finite adele `a` with component `n` away from `v` transports along `e : K ≃+* L`, carrying the
`v`-adic valuation to the `w`-adic valuation, to the finite adele `b` with component `n` away from
`w` and with `b w` the transport of `a v`. -/
private theorem finiteAdeleEquiv_eq_of_apply_of_ne (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w.valuation L (e x) = v.valuation K x) (n : ℕ)
    {a : FiniteAdeleRing (𝓞 K) K} {b : FiniteAdeleRing (𝓞 L) L}
    (hb : b w = HeightOneSpectrum.adicCompletionCongr v w e hw (a v))
    (ha : ∀ v' ≠ v, a v' = n) (hb' : ∀ w' ≠ w, b w' = n) :
    finiteAdeleEquiv K L e a = b := by
  have hweq : w = HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v :=
    (e.eq_equivOfRingEquiv_iff).mpr hw
  subst hweq
  refine FiniteAdeleRing.ext L fun w' ↦ ?_
  obtain ⟨v', rfl⟩ :=
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).surjective w'
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr e (e.valuation_equivOfRingEquiv v')]
  rcases eq_or_ne v' v with rfl | hne
  · exact hb.symm
  · rw [ha v' hne, map_natCast,
      hb' _ ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).injective.ne hne)]

variable {K L} in
/-- **Transport of single-place finite ideles.** If `e : K ≃+* L` carries the `v`-adic valuation
to the `w`-adic valuation, then transporting the finite idele concentrated at `v` with local
coordinate `x` along `e` gives the finite idele concentrated at `w` with local coordinate
`adicCompletionCongr v w e hw x`. -/
theorem unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hw : ∀ x, w.valuation L (e x) = v.valuation K x) (x : (v.adicCompletion K)ˣ) :
    Units.map (finiteAdeleEquiv K L e).toMonoidHom
        (FiniteAdeleRing.unitsOfAdicCompletion K v x) =
      FiniteAdeleRing.unitsOfAdicCompletion L w
        (Units.map (HeightOneSpectrum.adicCompletionCongr v w e hw).toMonoidHom x) := by
  refine Units.ext <| finiteAdeleEquiv_eq_of_apply_of_ne e hw 1 ?_ (fun v' h ↦ ?_) fun w' h ↦ ?_
  · simp [FiniteAdeleRing.ofAdicCompletion_apply_self]
  · simp [FiniteAdeleRing.ofAdicCompletion_apply_of_ne K h]
  · simp [FiniteAdeleRing.ofAdicCompletion_apply_of_ne L h]

variable {K L} in
/-- **Transport of single-place finite adeles.** If `e : K ≃+* L` carries the `v`-adic valuation
to the `w`-adic valuation, then transporting the finite adele concentrated at `v` with component
`x` along `e` gives the finite adele concentrated at `w` with component
`adicCompletionCongr v w e hw x`. -/
theorem finiteAdeleEquiv_single (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w.valuation L (e x) = v.valuation K x)
    (x : v.adicCompletion K) :
    finiteAdeleEquiv K L e (FiniteAdeleRing.single K v x) =
      FiniteAdeleRing.single L w (HeightOneSpectrum.adicCompletionCongr v w e hw x) :=
  finiteAdeleEquiv_eq_of_apply_of_ne e hw 0
    (by rw [FiniteAdeleRing.single_apply_self, FiniteAdeleRing.single_apply_self])
    (fun _ h ↦ by rw [FiniteAdeleRing.single_apply_of_ne h, Nat.cast_zero])
    fun _ h ↦ by rw [FiniteAdeleRing.single_apply_of_ne h, Nat.cast_zero]

variable {L} in
/-- At a place `u` fixed by `σ`, the component at `u` of the transport of a finite adele along
`σ ^ i` is the `i`-th power of the local action of `σ` on `L_u` applied to the component at `u`.
Adapted from `New.iterate_adeleMap_apply` in `src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean`
of `riemann-hypothesis` (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem finiteAdeleEquiv_pow_apply_of_valuation_eq {u : HeightOneSpectrum (𝓞 L)} {σ : L ≃+* L}
    (hσ : ∀ x, u.valuation L (σ x) = u.valuation L x) (i : ℕ) (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleEquiv L L (σ ^ i) a u =
      (HeightOneSpectrum.adicCompletionCongr u u σ hσ ^ i) (a u) := by
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr _
    (HeightOneSpectrum.valuation_pow_apply hσ i), HeightOneSpectrum.adicCompletionCongr_pow]

/-- The ring equivalence of full adele rings induced by a field isomorphism. -/
noncomputable def adeleEquiv (e : K ≃+* L) : AdeleRing (𝓞 K) K ≃+* AdeleRing (𝓞 L) L :=
  RingEquiv.prodCongr (infiniteAdeleEquiv K L e) (finiteAdeleEquiv K L e)

@[simp]
theorem adeleEquiv_fst (e : K ≃+* L) (a : AdeleRing (𝓞 K) K) :
    (adeleEquiv K L e a).1 = infiniteAdeleEquiv K L e a.1 :=
  (rfl)

@[simp]
theorem adeleEquiv_snd (e : K ≃+* L) (a : AdeleRing (𝓞 K) K) :
    (adeleEquiv K L e a).2 = finiteAdeleEquiv K L e a.2 :=
  (rfl)

/-- Transport of full adeles is continuous. Its inverse is the transport along `e.symm`. -/
@[continuity, fun_prop]
theorem continuous_adeleEquiv (e : K ≃+* L) : Continuous (adeleEquiv K L e) :=
  (continuous_infiniteAdeleEquiv K L e).prodMap (continuous_finiteAdeleEquiv K L e)

/-- The inverse transport of full adeles is transport along the inverse field isomorphism. -/
@[simp]
theorem adeleEquiv_symm (e : K ≃+* L) :
    (adeleEquiv K L e).symm = adeleEquiv L K e.symm := by
  ext a : 1
  exact Prod.ext (RingEquiv.congr_fun (infiniteAdeleEquiv_symm K L e) a.1)
    (RingEquiv.congr_fun (finiteAdeleEquiv_symm K L e) a.2)

/-- Field isomorphisms commute with the diagonal embeddings into the full adele rings. -/
@[simp]
theorem adeleEquiv_algebraMap (e : K ≃+* L) (x : K) :
    adeleEquiv K L e (algebraMap K _ x) = algebraMap L _ (e x) := by
  apply Prod.ext <;> simp

/-- Transport of full adeles along the identity field isomorphism is the identity. -/
@[simp]
theorem adeleEquiv_refl : adeleEquiv K K (RingEquiv.refl K) = RingEquiv.refl _ := by
  ext a : 1
  apply Prod.ext <;> simp

/-- Transport of full adeles respects composition of field isomorphisms. -/
@[simp]
theorem adeleEquiv_trans (M : Type*) [Field M] [NumberField M]
    (e : K ≃+* L) (f : L ≃+* M) :
    (adeleEquiv K L e).trans (adeleEquiv L M f) = adeleEquiv K M (e.trans f) := by
  ext a : 1
  apply Prod.ext
  · exact RingEquiv.congr_fun (infiniteAdeleEquiv_trans K L M e f) a.1
  · exact RingEquiv.congr_fun (finiteAdeleEquiv_trans K L M e f) a.2

end Equiv

section Galois

variable [NumberField L] [Algebra K L]

/-- The action of the field automorphism group on finite adeles, by ring automorphisms. It is
the finite component of `adeleGaloisAction` (`adeleGaloisAction_snd`). -/
noncomputable def finiteAdeleGaloisAction :
    (L ≃ₐ[K] L) →* (FiniteAdeleRing (𝓞 L) L ≃+* FiniteAdeleRing (𝓞 L) L) where
  toFun σ := finiteAdeleEquiv L L σ.toRingEquiv
  map_one' := finiteAdeleEquiv_refl L
  map_mul' σ τ := by
    ext a : 1
    exact (RingEquiv.congr_fun
      (finiteAdeleEquiv_trans L L L τ.toRingEquiv σ.toRingEquiv) a).symm

/-- Evaluation of the Galois action on finite adeles uses transport along the underlying field
automorphism. -/
theorem finiteAdeleGaloisAction_apply (σ : L ≃ₐ[K] L) (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleGaloisAction K L σ a = finiteAdeleEquiv L L σ.toRingEquiv a :=
  (rfl)

variable {K L} in
/-- Transport along an automorphism of `L` over `K` fixes the indicator of the finite places of
`L` above a set of finite places of `K`. -/
theorem finiteAdeleEquiv_indicatorOne_primesAbove (σ : L ≃ₐ[K] L)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    finiteAdeleEquiv L L σ.toRingEquiv
        (FiniteAdeleRing.indicatorOne (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)) =
      FiniteAdeleRing.indicatorOne (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) := by
  rw [finiteAdeleEquiv_indicatorOne]
  congr 1
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [HeightOneSpectrum.mem_primesAbove_iff,
      HeightOneSpectrum.under_equivOfRingEquiv_mapRingEquiv] using hv
  · intro hu
    let e := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    have h := HeightOneSpectrum.under_equivOfRingEquiv_mapRingEquiv σ (e.symm u)
    rw [Equiv.apply_symm_apply] at h
    rwa [HeightOneSpectrum.mem_primesAbove_iff, ← h, ← HeightOneSpectrum.mem_primesAbove_iff]

/-- A power of finite-adele transport along a field automorphism equals transport along the
corresponding power of the automorphism. Adapted from `New.adeleMap_gal_pow` in
`grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
@[simp]
theorem finiteAdeleEquiv_pow (σ : L ≃+* L) (i : ℕ) :
    (finiteAdeleEquiv L L σ) ^ i = finiteAdeleEquiv L L (σ ^ i) := by
  have hbase : finiteAdeleGaloisAction ℚ L σ.toRatAlgEquiv = finiteAdeleEquiv L L σ :=
    RingEquiv.ext fun a ↦ by
      simp only [finiteAdeleGaloisAction_apply, RingEquiv.toRingEquiv_toRatAlgEquiv]
  have hpow := (map_pow (finiteAdeleGaloisAction ℚ L) σ.toRatAlgEquiv i).symm
  rw [hbase] at hpow
  refine hpow.trans (RingEquiv.ext fun a ↦ ?_)
  simp only [finiteAdeleGaloisAction_apply, AlgEquiv.toRingEquiv_pow,
    RingEquiv.toRingEquiv_toRatAlgEquiv]

/-- A power of integral-adele transport along a field automorphism equals transport along the
corresponding power of the automorphism. -/
@[simp]
theorem integralAdeleEquiv_pow (σ : L ≃+* L) (i : ℕ) :
    (integralAdeleEquiv L L σ) ^ i = integralAdeleEquiv L L (σ ^ i) := by
  refine RingEquiv.ext fun x ↦ Subtype.ext ?_
  have h1 : (((integralAdeleEquiv L L σ) ^ i) x : FiniteAdeleRing (𝓞 L) L) =
      (finiteAdeleEquiv L L σ)^[i] x.val := by
    rw [RingAut.coe_pow (integralAdeleEquiv L L σ) i]
    exact Function.Semiconj.iterate_right (f := Subtype.val) (coe_integralAdeleEquiv L L σ) i x
  rw [h1, coe_integralAdeleEquiv, ← finiteAdeleEquiv_pow,
    RingAut.coe_pow (finiteAdeleEquiv L L σ) i]

/-- Powers of the Galois automorphism on `Ô_L` commute with the diagonal embedding of `𝓞 L`. -/
theorem integralAdeleEquiv_pow_algebraMap {K L : Type*} [Field K] [Field L] [NumberField L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (i : ℕ) (y : 𝓞 L) :
    ((integralAdeleEquiv L L σ.toRingEquiv) ^ i) (algebraMap (𝓞 L) _ y) =
      algebraMap (𝓞 L) _ ((σ ^ i) • y) := by
  rw [integralAdeleEquiv_pow, ← AlgEquiv.toRingEquiv_pow, integralAdeleEquiv_algebraMap]
  -- Both `mapRingEquiv (σ ^ i).toRingEquiv y` and `(σ ^ i) • y` coerce to `(σ ^ i) y`.
  exact congrArg (algebraMap (𝓞 L) _) (RingOfIntegers.ext rfl)

/-- For an extension `L / K` with `L` a number field, the `[L : K]`-th power of the induced
automorphism of `Ô_L` is the identity. -/
theorem integralAdeleEquiv_pow_finrank_eq_one {K L : Type*} [Field K] [Field L] [NumberField L]
    [Algebra K L] (σ : L ≃ₐ[K] L) :
    (integralAdeleEquiv L L σ.toRingEquiv) ^ Module.finrank K L = 1 := by
  by_cases hfin : FiniteDimensional K L
  · obtain ⟨k, hk⟩ := TauCeti.natCard_algEquiv_dvd_finrank K L
    have hσp : σ ^ Module.finrank K L = 1 := by
      rw [hk, pow_mul, pow_card_eq_one', one_pow]
    rw [integralAdeleEquiv_pow, ← AlgEquiv.toRingEquiv_pow, hσp, AlgEquiv.toRingEquiv_one,
      RingAut.one_eq_refl, integralAdeleEquiv_refl, ← RingAut.one_eq_refl]
  · rw [Module.finrank_of_infinite_dimensional hfin, pow_zero]

/-- The Galois action on finite adeles extends the action on the diagonally embedded number
field. -/
@[simp]
theorem finiteAdeleGaloisAction_algebraMap (σ : L ≃ₐ[K] L) (x : L) :
    finiteAdeleGaloisAction K L σ (algebraMap L _ x) = algebraMap L _ (σ x) :=
  finiteAdeleEquiv_algebraMap L L σ.toRingEquiv x

/-- The action of the automorphisms of `L / K` on finite adeles, by automorphisms of `K`-algebras.
The `K`-algebra structure on the finite adeles of `L` is an instance argument, and
`IsScalarTower K L _` says that it is the one that comes from the `L`-algebra structure. -/
noncomputable def finiteAdeleGaloisActionAlgEquiv [Algebra K (FiniteAdeleRing (𝓞 L) L)]
    [IsScalarTower K L (FiniteAdeleRing (𝓞 L) L)] :
    (L ≃ₐ[K] L) →* (FiniteAdeleRing (𝓞 L) L ≃ₐ[K] FiniteAdeleRing (𝓞 L) L) where
  toFun σ := .ofCommutes (finiteAdeleGaloisAction K L σ) fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K L, finiteAdeleGaloisAction_algebraMap, σ.commutes]
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp

/-- The underlying map of `finiteAdeleGaloisActionAlgEquiv` is the Galois action. -/
@[simp]
theorem coe_finiteAdeleGaloisActionAlgEquiv [Algebra K (FiniteAdeleRing (𝓞 L) L)]
    [IsScalarTower K L (FiniteAdeleRing (𝓞 L) L)] (σ : L ≃ₐ[K] L) :
    ⇑(finiteAdeleGaloisActionAlgEquiv K L σ) = finiteAdeleGaloisAction K L σ :=
  (rfl)

/-- The action of the field automorphism group on full adeles, by continuous ring automorphisms.
No normality hypothesis is needed to act; for a Galois extension this is the Galois action. -/
noncomputable def adeleGaloisAction :
    (L ≃ₐ[K] L) →* (AdeleRing (𝓞 L) L ≃+* AdeleRing (𝓞 L) L) where
  toFun σ := adeleEquiv L L σ.toRingEquiv
  map_one' := adeleEquiv_refl L
  map_mul' σ τ := by
    ext a : 1
    exact (RingEquiv.congr_fun
      (adeleEquiv_trans L L L τ.toRingEquiv σ.toRingEquiv) a).symm

/-- Evaluation of the Galois action uses transport along the underlying field automorphism. -/
theorem adeleGaloisAction_apply (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    adeleGaloisAction K L σ a = adeleEquiv L L σ.toRingEquiv a :=
  (rfl)

/-- The finite component of the Galois action on full adeles is the Galois action on finite
adeles. -/
@[simp]
theorem adeleGaloisAction_snd (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    (adeleGaloisAction K L σ a).2 = finiteAdeleGaloisAction K L σ a.2 :=
  (rfl)

/-- The Galois action extends the action on the diagonally embedded number field. -/
@[simp]
theorem adeleGaloisAction_algebraMap (σ : L ≃ₐ[K] L) (x : L) :
    adeleGaloisAction K L σ (algebraMap L _ x) = algebraMap L _ (σ x) :=
  adeleEquiv_algebraMap L L σ.toRingEquiv x

/-- The infinite component of the Galois action on full adeles is the Galois action on infinite
adeles. -/
@[simp]
theorem adeleGaloisAction_fst (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    (adeleGaloisAction K L σ a).1 = infiniteAdeleGaloisAction K L σ a.1 :=
  (rfl)

/-- **Transport commutes with extension of finite adeles.** If ring isomorphisms `e : K ≃+* K'` and
`f : L ≃+* L'` are compatible with `K → L` and `K' → L'`, then transporting the extension of a
finite adele `a` along `f` is extending the transport of `a` along `e`. Adapted from the step `θ_T`
of `New.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod` and the step `T_conj` of
`New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of `riemann-hypothesis`
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC). -/
theorem finiteAdeleEquiv_finiteAdeleExtension [NumberField K] {K' L' : Type*} [Field K']
    [NumberField K'] [Field L'] [NumberField L'] [Algebra K' L'] {e : K ≃+* K'} {f : L ≃+* L'}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x)) (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleEquiv L L' f (finiteAdeleExtension (𝓞 K) K (𝓞 L) L a) =
      finiteAdeleExtension (𝓞 K') K' (𝓞 L') L' (finiteAdeleEquiv K K' e a) :=
  congrFun ((FiniteAdeleRing.denseRange_algebraMap (𝓞 K) K).equalizer
    ((continuous_finiteAdeleEquiv L L' f).comp (continuous_finiteAdeleExtension ..))
    ((continuous_finiteAdeleExtension ..).comp (continuous_finiteAdeleEquiv K K' e))
    (funext fun x ↦ by simp [finiteAdeleEquiv_algebraMap, finiteAdeleExtension_algebraMap, hef]))
    a

open scoped NumberField.AdeleRing FiniteAdeleExtension in
/-- **Transport commutes with evaluation of extended polynomials.** If ring isomorphisms
`e : K ≃+* K'` and `f : L ≃+* L'` are compatible with `K → L` and `K' → L'`, then transporting the
value at a finite adele `y` of `L` of a polynomial `q` over the finite adeles of `K` along `f` is
the value at the transport of `y` of `q` with `e` applied to its coefficients. -/
theorem finiteAdeleEquiv_aeval [NumberField K] {K' L' : Type*} [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [Algebra K' L'] {e : K ≃+* K'} {f : L ≃+* L'}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x)) (y : 𝔸ᶠ[L]) (q : Polynomial 𝔸ᶠ[K]) :
    finiteAdeleEquiv L L' f (Polynomial.aeval y q) =
      Polynomial.aeval (finiteAdeleEquiv L L' f y)
        (q.map (finiteAdeleEquiv K K' e : 𝔸ᶠ[K] →+* 𝔸ᶠ[K'])) := by
  have h : (algebraMap 𝔸ᶠ[K'] 𝔸ᶠ[L']).comp (finiteAdeleEquiv K K' e : 𝔸ᶠ[K] →+* 𝔸ᶠ[K']) =
      (finiteAdeleEquiv L L' f : 𝔸ᶠ[L] →+* 𝔸ᶠ[L']).comp (algebraMap 𝔸ᶠ[K] 𝔸ᶠ[L]) :=
    RingHom.ext fun a ↦ by
      simpa only [RingHom.comp_apply, RingHom.coe_coe, algebraMap_finiteAdeleExtensionAlgebra] using
        (finiteAdeleEquiv_finiteAdeleExtension K L hef a).symm
  exact Polynomial.map_aeval_eq_aeval_map h q y

/-- **Transport commutes with extension of adeles.** If ring isomorphisms `e : K ≃+* K'` and
`f : L ≃+* L'` are compatible with `K → L` and `K' → L'`, then transporting the extension of an
adele `a` along `f` is extending the transport of `a` along `e`. -/
theorem adeleEquiv_adeleExtension [NumberField K] {K' L' : Type*} [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [Algebra K' L'] {e : K ≃+* K'} {f : L ≃+* L'}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x)) (a : AdeleRing (𝓞 K) K) :
    adeleEquiv L L' f (adeleExtension (𝓞 K) K (𝓞 L) L a) =
      adeleExtension (𝓞 K') K' (𝓞 L') L' (adeleEquiv K K' e a) := by
  refine RingHom.congr_fun (AdeleRing.ringHom_ext (𝓞 K) K
    (f := (adeleEquiv L L' f).toRingHom.comp (adeleExtension (𝓞 K) K (𝓞 L) L))
    (g := (adeleExtension (𝓞 K') K' (𝓞 L') L').comp (adeleEquiv K K' e).toRingHom)
    ((continuous_adeleEquiv L L' f).comp (continuous_adeleExtension ..))
    ((continuous_adeleExtension ..).comp (continuous_adeleEquiv K K' e)) (fun x ↦ ?_)
    fun b h₁ h₂ ↦ ?_) a
  · simp [adeleEquiv_algebraMap, adeleExtension_algebraMap, hef]
  · refine Prod.ext ?_ ?_ <;> simp [adeleEquiv_fst, adeleEquiv_snd, h₁, h₂]

/-- The Galois action fixes every adele extended from the base field, not only principal adeles. -/
@[simp]
theorem adeleGaloisAction_adeleExtension [NumberField K] (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 K) K) :
    adeleGaloisAction K L σ (adeleExtension (𝓞 K) K (𝓞 L) L a) =
      adeleExtension (𝓞 K) K (𝓞 L) L a := by
  rw [adeleGaloisAction_apply, adeleEquiv_adeleExtension K L (e := .refl K) σ.commutes,
    adeleEquiv_refl, RingEquiv.refl_apply]

/-- The Galois action fixes every finite adele extended from the base field. -/
theorem finiteAdeleGaloisAction_finiteAdeleExtension [NumberField K] (σ : L ≃ₐ[K] L)
    (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleGaloisAction K L σ (finiteAdeleExtension (𝓞 K) K (𝓞 L) L a) =
      finiteAdeleExtension (𝓞 K) K (𝓞 L) L a := by
  -- The finite component of `adeleGaloisAction_adeleExtension`.
  simpa only [adeleGaloisAction_snd, adeleExtension_snd] using
    congrArg Prod.snd (adeleGaloisAction_adeleExtension K L σ (0, a))

/-- Every automorphism acts continuously on full adeles. -/
@[continuity, fun_prop]
theorem continuous_adeleGaloisAction (σ : L ≃ₐ[K] L) :
    Continuous (adeleGaloisAction K L σ) :=
  continuous_adeleEquiv L L σ.toRingEquiv

/-- The action is jointly continuous when the automorphism group has its discrete topology,
as is appropriate for a finite extension. -/
theorem continuous_adeleGaloisAction_uncurry [TopologicalSpace (L ≃ₐ[K] L)]
    [DiscreteTopology (L ≃ₐ[K] L)] :
    Continuous (fun p : (L ≃ₐ[K] L) × AdeleRing (𝓞 L) L ↦ adeleGaloisAction K L p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr (continuous_adeleGaloisAction K L)

/-- The Galois action as a semiring action, available in the `AdeleGaloisAction` scope.
It is not a global instance, so competing actions on an adele ring remain available. -/
@[reducible]
noncomputable def adeleMulSemiringAction : MulSemiringAction (L ≃ₐ[K] L) (AdeleRing (𝓞 L) L) :=
  MulSemiringAction.compHom _ (adeleGaloisAction K L)

scoped[AdeleGaloisAction] attribute [instance]
  TauCeti.GlobalNumberFields.adeleMulSemiringAction

open scoped AdeleGaloisAction

/-- The scoped Galois action is evaluation of `adeleGaloisAction`. -/
@[simp]
theorem adele_smul_def (σ : L ≃ₐ[K] L) (a : AdeleRing (𝓞 L) L) :
    σ • a = adeleGaloisAction K L σ a :=
  (rfl)

/-- With the discrete topology on field automorphisms, the scoped Galois action is continuous. -/
instance [TopologicalSpace (L ≃ₐ[K] L)] [DiscreteTopology (L ≃ₐ[K] L)] :
    ContinuousSMul (L ≃ₐ[K] L) (AdeleRing (𝓞 L) L) :=
  ⟨continuous_adeleGaloisAction_uncurry K L⟩

end Galois

end TauCeti.GlobalNumberFields

namespace IsDedekindDomain.FiniteAdeleRing

open TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- **Transport of an element of `GL_ι(𝔸ᶠ)` supported at one place.** Let `e : K ≃+* L` carry the
`v`-adic valuation to the `w`-adic valuation. Transporting along `e` the element of `GL_ι(𝔸ᶠ_K)`
with component `g` at `v` and `1` elsewhere gives the element of `GL_ι(𝔸ᶠ_L)` with component
`e g` at `w` and `1` elsewhere. -/
theorem map_finiteAdeleEquiv_ofAdicCompletionGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : ∀ x, w.valuation L (e x) = v.valuation K x) (g : GL ι (v.adicCompletion K)) :
    Matrix.GeneralLinearGroup.map
        (finiteAdeleEquiv K L e : FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 L) L)
        (ofAdicCompletionGL K v g) =
      ofAdicCompletionGL L w (Matrix.GeneralLinearGroup.map
        (HeightOneSpectrum.adicCompletionCongr v w e hvw : _ →+* _) g) := by
  refine generalLinearGroup_ext fun w' ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [Matrix.GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ContinuousAlgHom.coe_coe, proj_apply]
  by_cases hw' : w' = w
  · subst hw'
    rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr e hvw, apply_eq_map_proj_apply,
      apply_eq_map_proj_apply, map_proj_ofAdicCompletionGL_self, map_proj_ofAdicCompletionGL_self,
      Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
  -- The place `v'` of `K` whose image is `w'` is not `v`, since the image of `v` is `w`.
  have h' := e.valuation_equivOfRingEquiv_symm w'
  have hne : (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w' ≠ v :=
    fun h ↦ hw' (by rw [e.eq_equivOfRingEquiv_iff.2 hvw, ← h, Equiv.apply_symm_apply])
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr e h', apply_eq_map_proj_apply,
    apply_eq_map_proj_apply, map_proj_ofAdicCompletionGL_of_ne hne,
    map_proj_ofAdicCompletionGL_of_ne hw']
  by_cases hij : i = j <;> simp [hij]

end IsDedekindDomain.FiniteAdeleRing
