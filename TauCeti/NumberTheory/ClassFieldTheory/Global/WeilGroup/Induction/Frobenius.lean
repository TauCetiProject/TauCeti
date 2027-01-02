/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Induction
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Relative
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius.CosetOrbits
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Charpoly

/-!
# The characteristic polynomial of a Frobenius element on an induced representation

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois, let `θ` be a character of the idele class group
of `E`, and let `Ind θ` be the representation of the relative Weil group `W_{L/K}` that is induced
from the character of `W_{L/E}` given by `θ` (`TauCeti.ClassFieldTheory.relativeGlobalWeilInd`). Let
`v` be a finite place of `K` that is unramified in `E`, such that `θ` is unramified at the places of
`E` above `v`. We prove that the characteristic polynomial of `Ind θ` at the Frobenius elements at
`v` is

`∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`,

where `u` runs over the places of `E` above `v`, `f(u ∣ v)` is the residue degree and `ϖ_u` is a
uniformizer at `u`. The extension `E/K` need not be Galois, and `v` may be ramified in `L`.

The Frobenius element `φ(g)` permutes the cosets of `W_{L/E}` in `W_{L/K}`. Its orbits correspond to
the places `u` above `v`, and the orbit of `u` has `f(u ∣ v)` elements
(`NumberField.frobeniusOrbitEquiv`). The conjugate of `φ(g) ^ f(u ∣ v)` that lies in `W_{L/E}` is
the image of an element of the Weil group of `E_u` of degree one, so its image in the idele class
group of `E` is the class of a uniformizer at `u`.

## Main results

* `TauCeti.ClassFieldTheory.IsLocalWeilMap.charpoly_relativeGlobalWeilInd`: the characteristic
  polynomial at the image of an element of degree one under a local Weil map.
* `TauCeti.ClassFieldTheory.charpoly_relativeGlobalWeilInd_of_mem_relativeGlobalWeilFrobeniusSet`:
  the characteristic polynomial at all Frobenius elements at `v`.
* `TauCeti.ClassFieldTheory.eventually_charpoly_relativeGlobalWeilInd`: for a Hecke character `θ`,
  the characteristic polynomial at the Frobenius elements at almost all places.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Symp. Pure Math. 33, part 2, 1979, §§1 and 3.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, Proposition 10.4 (iv), for the same
  computation with Artin L-functions.
-/

public section

noncomputable section

open Filter IsDedekindDomain NumberField Polynomial TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

variable {K E L : Type} [Field K] [Field E] [Field L] [NumberField K] [NumberField E]
  [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [IsGalois K L]
  [IsGalois E L] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
  [w.asIdeal.LiesOver v.asIdeal]
  {κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
  {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L}

/-- **The return elements of a Frobenius.** Let `g` have degree one and let `u` be the place of `E`
below the place `x⁻¹ w` of `L`. If `x⁻¹ φ(g) ^ f(u ∣ v) x` lies in `W_{L/E}`, then its image in
`C_E` is the class of a uniformizer at `u`. -/
private theorem IsLocalWeilMap.exists_mul_eq_mul_inclusion (h : IsLocalWeilMap κ φ)
    {g : WeilGroup (v.adicCompletion K)} (hg : weilDegree (v.adicCompletion K) g = .ofAdd 1)
    {u : HeightOneSpectrum (𝓞 E)} (x : RelativeGlobalWeilGroup K L)
    (hu : u.asIdeal = ((relativeGlobalWeilExtension K L).rightHom x⁻¹ • w.asIdeal).under (𝓞 E))
    (hx : x⁻¹ * (φ g ^ u.asIdeal.inertiaDeg (𝓞 K) * x) ∈ relativeGlobalWeilSubgroup K E L) :
    ∃ (r : RelativeGlobalWeilGroup E L) (y : (u.adicCompletion E)ˣ),
      φ g ^ u.asIdeal.inertiaDeg (𝓞 K) * x = x * relativeGlobalWeilInclusion K E L r ∧
        IsUniformizer (u.adicCompletion E) y ∧
          relativeGlobalWeilToIdeleClass E L r =
            IdeleClassGroup.ofAdicCompletion (𝓞 E) E u y := by
  -- The conjugate of `φ` by `x⁻¹` is a local Weil map for the place `x⁻¹ w`, which is above `u`.
  obtain ⟨w', hw'⟩ : ∃ w' : HeightOneSpectrum (𝓞 L),
      w'.asIdeal = (relativeGlobalWeilExtension K L).rightHom x⁻¹ • w.asIdeal :=
    ⟨_, HeightOneSpectrum.asIdeal_smul _ w⟩
  have : w'.asIdeal.LiesOver v.asIdeal := hw' ▸ inferInstance
  have : w'.asIdeal.LiesOver u.asIdeal := ⟨by rw [hu, hw']⟩
  obtain ⟨κ', h'⟩ := h.exists_conj x⁻¹ hw'
  obtain ⟨r, hr⟩ := hx
  rw [MonoidHom.coe_ofClass] at hr
  obtain ⟨y, hy, hdeg⟩ := h'.exists_relativeGlobalWeilToIdeleClass_eq (u := u)
    (g := g ^ u.asIdeal.inertiaDeg (𝓞 K)) (r := r) (by
      rw [hr, MonoidHom.comp_apply, map_pow, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        mul_assoc])
  refine ⟨r, y, by rw [hr, mul_inv_cancel_left], (isUniformizer_def y).2 ?_, hy⟩
  rw [map_pow, hg] at hdeg
  exact pow_left_injective (Ideal.inertiaDeg_pos _ _).ne' hdeg

/-- **The characteristic polynomial of a Frobenius element on `Ind θ`.** Let `v` be a finite place
of `K` that is unramified in `E`, and suppose that `θ` is unramified at all places `u` of `E` above
`v`, in the sense that it takes the same value at the classes of all uniformizers at `u`. Then the
image in `W_{L/K}` of an element of degree one of the Weil group of `K_v` acts on `Ind θ` with
characteristic polynomial `∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`. -/
theorem IsLocalWeilMap.charpoly_relativeGlobalWeilInd {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (h : IsLocalWeilMap κ φ) {g : WeilGroup (v.adicCompletion K)}
    (hg : weilDegree (v.adicCompletion K) g = .ofAdd 1)
    (hv : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) {θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ}
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x : (u.adicCompletion E)ˣ, IsUniformizer (u.adicCompletion E) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = θ (primeIdeleClass E u)) :
    (relativeGlobalWeilInd K L θ (φ g)).charpoly =
      ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
        (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A)) := by
  classical
  set S := relativeGlobalWeilExtension K L
  set H := (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range
  have hσ : IsArithFrobAt (𝓞 K) (S.rightHom (φ g)) w.asIdeal := h.isArithFrobAt_rightHom hg
  have hH : relativeGlobalWeilSubgroup K E L = H.comap S.rightHom :=
    range_relativeGlobalWeilInclusion K E L
  let ι := MulAction.orbitRel.Quotient (Subgroup.zpowers (S.rightHom (φ g))) (Gal(L/K) ⧸ H)
  have := Fintype.ofFinite ι
  -- Representatives in `W_{L/K}` of the orbits on the cosets, and the corresponding places of `E`.
  choose x hx using fun q : ι ↦ S.rightHom_surjective q.out.out
  have hxq (q : ι) : (S.rightHom (x q) : Gal(L/K) ⧸ H) = q.out := by rw [hx, QuotientGroup.out_eq']
  let p := frobeniusOrbitEquiv E hv hσ
  have hp (q : ι) : (p q).val.asIdeal = (S.rightHom (x q)⁻¹ • w.asIdeal).under (𝓞 E) := by
    rw [map_inv, ← asIdeal_frobeniusOrbitEquiv_mk E hv hσ, hxq, Quotient.out_eq']
  have hd (q : ι) : Function.minimalPeriod (S.rightHom (φ g) • ·) q.out =
      (p q).val.asIdeal.inertiaDeg (𝓞 K) := by
    have := hv (((S.rightHom (x q))⁻¹ • w.asIdeal).under (𝓞 E)) inferInstance inferInstance
    rw [hp, map_inv, ← minimalPeriod_smul_mk_eq_inertiaDeg E hσ, hxq]
  have hmem (q : ι) : (x q)⁻¹ * (φ g ^ (p q).val.asIdeal.inertiaDeg (𝓞 K) * x q) ∈
      relativeGlobalWeilSubgroup K E L := by
    rw [hH, Subgroup.mem_comap, map_mul, map_inv, map_mul, map_pow, ← QuotientGroup.eq, hxq, ← hd,
      ← smul_eq_mul, ← MulAction.Quotient.smul_coe, hxq, eq_comm,
      MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
  choose r y hr hy hry using fun q ↦ h.exists_mul_eq_mul_inclusion hg (x q) (hp q) (hmem q)
  rw [ContinuousRep.charpoly_ind_apply_of_eq_comap _ _ (isOpen_relativeGlobalWeilSubgroup K E L)
    hH x hxq (fun q ↦ relativeGlobalWeilSubgroupEquiv K L (r q)) fun q ↦ by
      rw [hd, hr, coe_relativeGlobalWeilSubgroupEquiv],
    ← finprod_comp_equiv p, finprod_eq_prod_of_fintype]
  refine Fintype.prod_congr _ _ fun q ↦ ?_
  rw [ContinuousRep.charpoly_ofCharacter_apply, relativeGlobalWeilSubgroupHomEquiv_apply, hry,
    hθ _ (p q).property _ (hy q), hd]
  simp

/-- **The characteristic polynomial of the Frobenius elements at `v` on `Ind θ`**, for a place `v`
of `K` that is unramified in `E` and such that `θ` is unramified at the places of `E` above `v`. -/
theorem charpoly_relativeGlobalWeilInd_of_mem_relativeGlobalWeilFrobeniusSet {A : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {r : RelativeGlobalWeilGroup K L}
    (hr : r ∈ relativeGlobalWeilFrobeniusSet K L v)
    (hv : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) {θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ}
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x : (u.adicCompletion E)ˣ, IsUniformizer (u.adicCompletion E) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = θ (primeIdeleClass E u)) :
    (relativeGlobalWeilInd K L θ r).charpoly =
      ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
        (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : A)) := by
  obtain ⟨w, _, κ, φ, g, h, hg, rfl⟩ := mem_relativeGlobalWeilFrobeniusSet_iff.1 hr
  exact h.charpoly_relativeGlobalWeilInd hg hv hθ

/-- At almost all places `v` of `K`, the characteristic polynomial of the Frobenius elements at `v`
on the representation induced from a Hecke character `θ` of `E` is
`∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`. -/
theorem eventually_charpoly_relativeGlobalWeilInd (θ : HeckeCharacter E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ w ∈ relativeGlobalWeilFrobeniusSet K L v,
      LinearMap.charpoly (M := relativeGlobalWeilIndV K L θ) (relativeGlobalWeilInd K L θ w) =
        ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
          (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : ℂ)) := by
  -- Only finitely many places of `K` lie below a place of `E` at which `θ` is ramified.
  have hfin := (eventually_cofinite.1 θ.eventually_conductorExponent_eq_zero).image
    (HeightOneSpectrum.under (𝓞 K))
  filter_upwards [hfin.eventually_cofinite_notMem,
    (Chebotarev.ramifiedPrimes K E).finite_toSet.eventually_cofinite_notMem] with v hθ hv w hw
  refine charpoly_relativeGlobalWeilInd_of_mem_relativeGlobalWeilFrobeniusSet hw
    ((Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).1 hv) fun u hu x hx ↦ ?_
  have hu₀ : θ.conductorExponent u = 0 := by_contra fun h ↦
    hθ ⟨u, h, (HeightOneSpectrum.under_eq_iff_liesOver ..).2 hu⟩
  rw [← HeckeCharacter.finiteComponent_apply]
  exact HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass hu₀
    (u.isUniformizer_iff_valued_eq_exp_neg_one.1 hx)

end TauCeti.ClassFieldTheory
