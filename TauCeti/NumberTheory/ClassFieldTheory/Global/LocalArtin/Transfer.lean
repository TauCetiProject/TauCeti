/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Abelianization.Transfer
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.CosetOrbits
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index

/-!
# Transfer functoriality of the global Artin map in the ground field

Let `K ⊆ E ⊆ L` be number fields with `L/K` finite Galois. Extending idele classes along
`ideleClassExtension K E : C_K →* C_E` intertwines the global Artin maps of `L/K` and of `L/E`
with the group-theoretic transfer (Verlagerung)
`Group.Abelianization.transferOfInjective : Gal(L/K)^ab →* Gal(L/E)^ab` along the inclusion
`Gal(L/E) ↪ Gal(L/K)`: for every `c ∈ C_K`,

```text
Art_{L/E} (i_{E/K} c) = Ver (Art_{L/K} c)      in Gal(L/E)^ab
```

(`globalArtinMap_ideleClassExtension`). Dual to `globalArtinMap_ideleClassNormMap` and paired with
`globalArtinMap_comp`, this completes the functoriality of `globalArtinMap` in towers of number
fields; it is the global form of the transfer diagram `ClassFormation.artinMap_groundInclusion` of
an abstract class formation.

The proof reduces to unramified uniformizers. Both sides are homomorphisms `C_K →* Gal(L/E)^ab`
whose kernels contain open preimages of idele-class norm groups (`isOpen_range_ideleClassNormMap`,
`continuous_ideleClassExtension`). By `ideleClassGroup_hom_ext_of_isOpen_ker`, applied to a modulus
divisible by every prime in `ramifiedSupport K L`, it suffices to compare the two maps on the idele
class of a uniformizer `π ∈ K_vˣ` at a finite place `v` unramified in `L`.

At such a place `v`, fix a prime `Q₀` of `𝓞 L` above `v` and an arithmetic Frobenius
`σ ∈ Gal(L/K)` at `Q₀`. Extending `ofAdicCompletion v π` to `C_E` splits over the places `w` of `E`
above `v` (`ideleClassExtension_ofAdicCompletion`), and at each `w` the image of `π` in `E_w`
remains a uniformizer because `E_w / K_v` is unramified. On the Galois side, the `⟨σ⟩`-orbits on
`Gal(L/K) ⧸ H` correspond to the places `w` of `E` above `v` (`NumberField.frobeniusOrbitEquiv`),
with orbit size `f(w | v)` (`NumberField.minimalPeriod_smul_mk_eq_inertiaDeg`). The transfer factor
`g_q⁻¹ * σ ^ f(w | v) * g_q` is the relative arithmetic Frobenius in `Gal(L/E)` at `g_q⁻¹ • Q₀`
(`NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg`), matching the `w`-factor on the
idele side term by term.

## Main results

* `TauCeti.ClassFieldTheory.globalArtinMap_ideleClassExtension`: the global Artin symbol over an
  intermediate field of an extended idele class is the group-theoretic transfer of its global Artin
  symbol over the ground field.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§4–5.
* J. Neukirch, *Algebraic Number Theory*, Chapter IV, §6 and Chapter VI, §5.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField GlobalNumberFields _root_.MulAction
open scoped AdicCompletionExtension Pointwise

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E] [Algebra K E]
  {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L]

omit [NumberField K] [NumberField E] [IsGalois E L] in
/-- Given an arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q₀` and a coset `c ∈ Gal(L/K) ⧸ Gal(L/E)`
whose `σ`-orbit period equals the inertia degree of `(c.out⁻¹ • Q₀).under (𝓞 E)` over `𝓞 K`, the
preimage in `Gal(L/E)` of `c.out⁻¹ * σ ^ minimalPeriod (σ • ·) c * c.out` is an arithmetic
Frobenius over `𝓞 E` at `c.out⁻¹ • Q₀`. -/
private lemma isArithFrobAt_ofInjective_symm_out_conj_pow
    (Q₀ : Ideal (𝓞 L)) [Q₀.IsMaximal] {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q₀)
    (c : Gal(L/K) ⧸ (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range)
    [Algebra.IsUnramifiedAt (𝓞 K) (c.out⁻¹ • Q₀)]
    (hperiod : Function.minimalPeriod (σ • ·) c = ((c.out⁻¹ • Q₀).under (𝓞 E)).inertiaDeg (𝓞 K)) :
    IsArithFrobAt (𝓞 E)
      ((MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K (S := E) (A := L))).symm
        ⟨c.out⁻¹ * σ ^ Function.minimalPeriod (σ • ·) c * c.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem _ σ c⟩)
      (c.out⁻¹ • Q₀) := by
  have hσ_conj : IsArithFrobAt (𝓞 K) (c.out⁻¹ * σ * c.out) (c.out⁻¹ • Q₀) := by
    simpa only [mul_assoc, inv_inv] using hσ.conj c.out⁻¹
  rw [NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg hσ_conj,
    ← AlgEquiv.restrictScalarsHom_apply,
    MonoidHom.apply_ofInjective_symm (AlgEquiv.restrictScalarsHom_injective K (S := E) (A := L)),
    ← hperiod]
  simpa [MulAut.conj_apply, mul_assoc] using
    (map_pow (MulAut.conj c.out⁻¹) σ (Function.minimalPeriod (σ • ·) c))

/-- Single-place transfer identity at a finite place `v` of `K` unramified in `L` and a uniformizer
`π ∈ K_vˣ`. -/
private lemma globalArtinMap_ideleClassExtension_ofAdicCompletion_of_isUniformizer
    (ι : L →ₐ[K] SeparableClosure K) (ι' : L →ₐ[E] SeparableClosure E)
    {v : HeightOneSpectrum (𝓞 K)} (hv_unram : v ∉ TauCeti.NumberField.ramifiedSupport K L)
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    (globalArtinMap E L ι' (.ofMul (ideleClassExtension K E
        (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)))).toMul =
      Group.Abelianization.transferOfInjective
        (f := (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)))
        (AlgEquiv.restrictScalarsHom_injective K)
        (globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π))).toMul := by
  classical
  let f : Gal(L/E) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  have hf : Function.Injective f := AlgEquiv.restrictScalarsHom_injective K
  let H : Subgroup Gal(L/K) := f.range
  obtain ⟨wL₀, hwL₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  let Q₀ : Ideal (𝓞 L) := wL₀.asIdeal
  have : Q₀.IsMaximal := wL₀.isMaximal
  have : Q₀.LiesOver v.asIdeal := hwL₀ ▸ inferInstance
  have hL : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := fun Q _ _ ↦
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hv_unram Q
  have hE : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := fun 𝔮 _ _ ↦
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn hL 𝔮
  have : Algebra.IsUnramifiedAt (𝓞 K) Q₀ := hL Q₀ inferInstance inferInstance
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q₀ wL₀.ne_bot
  -- Bijection between `⟨σ⟩`-orbits on `Gal(L/K) ⧸ H` and finite places of `E` above `v`.
  let e := NumberField.frobeniusOrbitEquiv E hE hσ
  have := Fintype.ofEquiv _ e
  let φ : IdeleClassGroup (𝓞 E) E →* Group.Abelianization Gal(L/E) :=
    MonoidHom.toAdditive.symm (globalArtinMap E L ι')
  have hφ : (globalArtinMap E L ι' (.ofMul (ideleClassExtension K E
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)))).toMul =
      φ (ideleClassExtension K E (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) := by
    simp only [φ, MonoidHom.toAdditive_symm_apply_apply]
  rw [hφ, ideleClassExtension_ofAdicCompletion, finprod_eq_prod_of_fintype, map_prod,
    globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι v Q₀ hσ π,
    (isUniformizer_def π).1 hπ, toAdd_ofAdd, zpow_one, toMul_ofMul,
    Group.Abelianization.transferOfInjective_eq_prod_quotient_orbitRel_zpowers_quot,
    ← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  set g_q : Gal(L/K) := q.out.out
  set Q_q : Ideal (𝓞 L) := g_q⁻¹ • Q₀
  have : Algebra.IsUnramifiedAt (𝓞 K) Q_q := hL Q_q inferInstance inferInstance
  have : Algebra.IsUnramifiedAt (𝓞 K) (Q_q.under (𝓞 E)) := .of_liesOver (𝓞 K) _ Q_q
  have hw_q_ideal : (e q).val.asIdeal = Q_q.under (𝓞 E) := by
    rw [← NumberField.asIdeal_frobeniusOrbitEquiv_mk E hE hσ g_q, QuotientGroup.out_eq',
      Quotient.out_eq']
  have : Q_q.LiesOver (e q).val.asIdeal := ⟨hw_q_ideal⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) (e q).val.asIdeal := hE _ (e q).val.isPrime (e q).property
  have : Algebra.IsUnramifiedAt (𝓞 E) Q_q := .of_restrictScalars (𝓞 K) Q_q
  set τ_q : Gal(L/E) := (MonoidHom.ofInjective hf).symm
    ⟨g_q⁻¹ * σ ^ Function.minimalPeriod (σ • ·) q.out * g_q,
      QuotientGroup.out_conj_pow_minimalPeriod_mem H σ q.out⟩
  have hτ_q : IsArithFrobAt (𝓞 E) τ_q Q_q :=
    isArithFrobAt_ofInjective_symm_out_conj_pow Q₀ hσ q.out
      (by rw [← NumberField.minimalPeriod_smul_mk_eq_inertiaDeg E hσ, QuotientGroup.out_eq'])
  simp only [φ, MonoidHom.toAdditive_symm_apply_apply]
  rw [globalArtinMap_ofAdicCompletion_eq_of_isArithFrobAt L ι' (e q).val Q_q hτ_q,
    HeightOneSpectrum.normalizedValuation_adicCompletionExtension_of_isUnramifiedAt v (e q).val,
    (isUniformizer_def π).1 hπ, toAdd_ofAdd, zpow_one, toMul_ofMul]

/-- **Transfer functoriality of the global Artin map in the ground field.** Let `K ⊆ E ⊆ L` be
number fields with `L/K` finite Galois, embedded in separable closures of `K` and of `E` by `ι` and
`ι'`. Extending `c ∈ C_K` to `C_E` and taking its global Artin symbol in `Gal(L/E)^ab` gives the
group-theoretic transfer (Verlagerung) of the global Artin symbol of `c` in `Gal(L/K)^ab` along
`Gal(L/E) ↪ Gal(L/K)`:

```text
Art_{L/E} (i_{E/K} c) = Ver (Art_{L/K} c).
```

The instance `IsGalois E L` follows from `IsGalois K L` (`IsGalois.tower_top_of_isGalois`). -/
theorem globalArtinMap_ideleClassExtension (ι : L →ₐ[K] SeparableClosure K)
    (ι' : L →ₐ[E] SeparableClosure E) (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap E L ι' (.ofMul (ideleClassExtension K E c)) =
      (Group.Abelianization.transferOfInjective
        (f := (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)))
        (AlgEquiv.restrictScalarsHom_injective K)).toAdditive
        (globalArtinMap K L ι (.ofMul c)) := by
  classical
  let φ : IdeleClassGroup (𝓞 E) E →* Group.Abelianization Gal(L/E) :=
    MonoidHom.toAdditive.symm (globalArtinMap E L ι')
  let F : IdeleClassGroup (𝓞 K) K →* Group.Abelianization Gal(L/E) :=
    φ.comp (ideleClassExtension K E)
  let G : IdeleClassGroup (𝓞 K) K →* Group.Abelianization Gal(L/E) :=
    (Group.Abelianization.transferOfInjective
      (f := (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)))
      (AlgEquiv.restrictScalarsHom_injective K)).comp
      (MonoidHom.toAdditive.symm (globalArtinMap K L ι))
  -- Both kernels are open in `C_K`, so it suffices to compare the maps on uniformizers at the
  -- places unramified in `L`.
  have hF : IsOpen (F.ker : Set (IdeleClassGroup (𝓞 K) K)) := by
    have hker : F.ker = (ideleClassNormMap E L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 E) E).range.comap
          (ideleClassExtension K E) := by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_comap, ← globalArtinMap_eq_zero_iff E L ι']
      exact toMul_eq_one
    rw [hker, Subgroup.coe_comap]
    exact (isOpen_range_ideleClassNormMap E L).preimage (continuous_ideleClassExtension K E)
  have hG : IsOpen (G.ker : Set (IdeleClassGroup (𝓞 K) K)) := by
    refine Subgroup.isOpen_mono (fun x hx ↦ ?_) (isOpen_range_ideleClassNormMap K L)
    have h0 := (globalArtinMap_eq_zero_iff K L ι x).mpr hx
    rw [MonoidHom.mem_ker]
    simp [G, h0]
  -- The modulus is divisible by every prime that ramifies in `L`.
  let 𝔪 : Modulus K :=
    Modulus.ofIdeal (∏ v ∈ TauCeti.NumberField.ramifiedSupport K L, v.asIdeal) (by
      rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
      exact fun v _ ↦ by simpa using v.ne_bot)
  have hFG : F = G :=
    ideleClassGroup_hom_ext_of_isOpen_ker (𝔪 := 𝔪) hF hG fun v hv ↦ by
      obtain ⟨π, hπ⟩ := exists_isUniformizer (v.adicCompletion K)
      refine ⟨π, hπ, ?_⟩
      have hv_unram : v ∉ TauCeti.NumberField.ramifiedSupport K L := fun hram ↦ hv (by
        rw [Modulus.mem_support_iff, Modulus.ofIdeal_finitePart]
        exact Finset.dvd_prod_of_mem _ hram)
      simp only [F, G, φ, MonoidHom.comp_apply, MonoidHom.toAdditive_symm_apply_apply]
      exact globalArtinMap_ideleClassExtension_ofAdicCompletion_of_isUniformizer ι ι' hv_unram hπ
  exact congrArg Additive.ofMul (DFunLike.congr_fun hFG c)

end TauCeti.ClassFieldTheory
