/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.LocalGlobal.TateShafarevich
import TauCeti.RepresentationTheory.Continuous.TopRep.Discrete

/-!
# Vanishing of `Sha²(K, μₙ)` for a number field

Let `K` be a number field and `n ≥ 1`. A class in `H²(G_K, μₙ)` whose localizations at all finite
and all infinite places vanish is zero. Indeed `H²(G_K, μₙ)` embeds into `Br K` (`h2MuToBr`). If
the class restricts to zero over a completion, then its image in `Br K` is split there
(`brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero`), and a Brauer class that vanishes at all places
is zero (`brLocalization_injective`).

The localizations are the restriction maps to the completions
`TauCeti.GlobalNumberFields.Place.Completion` of `K` at all its places, finite and infinite. The
theorem holds for `μₙ` as a representation over any ring of scalars, so it applies to
`muNRep n K`, whose scalars are `ZMod n`. Mathlib's `ContinuousCohomology.tateShafarevich` is the
common kernel of these maps for representations over `ℤ`, and it vanishes for `μₙ`.

The theorem also holds for every discrete representation `X` of `G_K` that is isomorphic to `μₙ` as
an abelian group with an action of `G_K`: the scalars of `X` can be carried to `μₙ`. If `K` contains
a primitive `n`th root of unity, then `G_K` acts trivially on `μₙ`, so this applies to every
discrete `X` with trivial action whose underlying group is `ℤ/n`, over any ring of scalars. Examples
are `trivialFp n G_K` over `ZMod n` and, for `n = 2` and every number field, `trivialF2 G_K` over
`ℤ`. Without the root of unity the statement for `ℤ/n` can fail for composite `n`.

For a prime `p` no root of unity is needed: `Sha²(K, ℤ/p) = 0` for every number field `K`. Over
`L = K(μ_p)` the group `Sha²(L, ℤ/p)` vanishes by the case above, and `[L : K]` divides `p - 1`, so
it is prime to `p`; restriction to `L` is therefore injective on `H²(G_K, ℤ/p)` and maps
`Sha²(K, ℤ/p)` into `Sha²(L, ℤ/p)`.

## Main results

* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_kummerCoeff`: a class in
  `H²(G_K, μₙ)` that vanishes at all places is zero, over any ring of scalars.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_kummerCoeff_eq_bot`: `Sha²(K, μₙ) = 0`.
* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_of_addEquiv_kummerCoeff`: the same
  for the classes in `H²(G_K, X)`, if `X` is discrete and equivariantly isomorphic to `μₙ`.
* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod`: a class in
  `H²(G_K, X)` that vanishes at all places is zero if `K` contains a primitive `n`th root of unity
  and `X` is a discrete representation with trivial action and underlying group `ℤ/n`, over any
  ring of scalars. The cases over `ZMod n` are
  `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_trivialFp` and
  `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_trivialFp_two`.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_eq_bot_of_addEquiv_zmod`: `Sha²(K, X) = 0` for such
  an `X` over `ℤ`, and `TauCeti.ClassFieldTheory.tateShafarevich_two_trivialF2_eq_bot`:
  `Sha²(K, ℤ/2) = 0` for every number field `K`.
* `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod_of_prime`: for
  every number field `K` and every prime `p`, a class in `H²(G_K, X)` that vanishes at all places is
  zero if `X` is a discrete representation with trivial action and underlying group `ℤ/p`, over any
  ring of scalars. The case over `ZMod p` is
  `TauCeti.ClassFieldTheory.eq_zero_of_resMap_completion_eq_zero_trivialFp_of_prime`, and the case
  over `ℤ` is `TauCeti.ClassFieldTheory.tateShafarevich_two_eq_bot_of_addEquiv_zmod_of_prime`:
  `Sha²(K, ℤ/p) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6 and (9.1.3).
* L. Qian, *Potential automorphy for `GL_n`*, §2, proof of Lemma 2.1, for the passage to `K(μ_p)`
  in the prime case.
-/

public section

open CategoryTheory IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open ContCohomology
open _root_.ContinuousCohomology (resMap tateShafarevich)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- **A class in `H²(G_K, μₙ)` of a number field `K` that vanishes at all places is zero**: if its
restrictions to the completions of `K` at all places, finite and infinite, vanish, then the class
is zero. Here `μₙ` is a representation over any ring `R` of scalars; for `R = ZMod n` it is
`muNRep n K`. -/
theorem eq_zero_of_resMap_completion_eq_zero_kummerCoeff {R : Type*} [Ring R] [TopologicalSpace R]
    [Module R (KummerCoeff K n)] [SMulCommClass (AbsoluteGaloisGroup K) R (KummerCoeff K n)]
    [ContinuousSMul R (KummerCoeff K n)]
    {x : continuousCohomology 2 (galRepOfModule R K (KummerCoeff K n))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := (galRepOfModuleH2Equiv R K (KummerCoeff K n)).surjective x
  -- The Brauer class of `y` vanishes at every place, so it is zero.
  have hbr : h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) y) = 0 := by
    refine brLocalization_injective K (Eq.trans ?_ (map_zero _).symm)
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · exact (brLocalization_fst_apply K _ v).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inl v)))
    · exact (brLocalization_snd_apply K _ w).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inr w)))
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  have hy : y = 0 := (AddEquiv.map_eq_zero_iff _).1 <|
    h2MuToBr_injective n K hn (hbr.trans (map_zero _).symm)
  exact (congrArg _ hy).trans (AddEquiv.map_zero _)

variable (K n) in
/-- **`Sha²(K, μₙ) = 0` for a number field `K`**: Mathlib's Tate–Shafarevich kernel of `μₙ` in
degree two, for the completions at all places, finite and infinite, is trivial. -/
theorem tateShafarevich_two_kummerCoeff_eq_bot :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K (KummerCoeff K n)) 2 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    eq_zero_of_resMap_completion_eq_zero_kummerCoeff
      ((_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx)

/-- **A class in `H²(G_K, X)` that vanishes at all places is zero, if `X` is isomorphic to `μₙ`**:
here `X` is a discrete representation of `G_K` over any ring `R` of scalars, and `d` is an additive
isomorphism of `μₙ` with `X` that commutes with the action of `G_K`. No compatibility of `d` with
scalars is needed, because the scalars of `X` can be carried to `μₙ`. -/
theorem eq_zero_of_resMap_completion_eq_zero_of_addEquiv_kummerCoeff {R : Type*} [Ring R]
    [TopologicalSpace R] {X : TopRep.{0} R (Field.absoluteGaloisGroup K)} [DiscreteTopology X.V]
    (d : KummerCoeff K n ≃+ X.V)
    (hd : ∀ (g : Field.absoluteGaloisGroup K) (k : KummerCoeff K n),
      d (absoluteGaloisGroupRestrictEquiv K g • k) = X.ρ g (d k))
    {x : continuousCohomology 2 X}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 := by
  -- The scalars of `X`, carried to `μₙ` along `d`.
  let : Module R (KummerCoeff K n) := d.module R
  have hdef (c : R) (k : KummerCoeff K n) : c • k = d.symm (c • d k) :=
    Equiv.smul_def d.toEquiv c k
  have hsmul (c : R) (k : KummerCoeff K n) : d (c • k) = c • d k := by
    rw [hdef, d.apply_symm_apply]
  have : SMulCommClass (AbsoluteGaloisGroup K) R (KummerCoeff K n) := ⟨fun g c k ↦ by
    obtain ⟨g, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective g
    exact d.injective (by rw [hd, hsmul, hsmul, hd, map_smul])⟩
  have hcont : Continuous fun p : R × KummerCoeff K n ↦ d.symm (p.1 • d p.2) :=
    (continuous_of_discreteTopology (f := d.symm)).comp
      (continuous_fst.smul ((continuous_of_discreteTopology (f := d)).comp continuous_snd))
  have : ContinuousSMul R (KummerCoeff K n) := ⟨hcont.congr fun p ↦ (hdef p.1 p.2).symm⟩
  -- `d` as an isomorphism of coefficients. It is injective on cohomology.
  let i : X ≅ galRepOfModule R K (KummerCoeff K n) := TopRep.isoOfAddEquiv
    (d.symm.trans (galRepOfModuleEquiv R K (KummerCoeff K n)))
    (fun c m ↦ by
      obtain ⟨k, rfl⟩ := d.surjective m
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, ← hsmul, d.symm_apply_apply,
        d.symm_apply_apply, galRepOfModuleEquiv_map_smul])
    fun g m ↦ by
      obtain ⟨k, rfl⟩ := d.surjective m
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, ← hd, d.symm_apply_apply,
        d.symm_apply_apply, galRepOfModuleEquiv_smul]
  have h0 : ((continuousCohomologyFunctor R (Field.absoluteGaloisGroup K) 2).map i.hom).hom x = 0 :=
    eq_zero_of_resMap_completion_eq_zero_kummerCoeff (R := R) (n := n)
      (x := ((continuousCohomologyFunctor R (Field.absoluteGaloisGroup K) 2).map i.hom).hom x)
      fun v ↦ _root_.TauCeti.ContinuousCohomology.resMap_id_coeffMap_eq_zero _ i.hom 2 (hx v)
  have : IsIso ((continuousCohomologyFunctor R (Field.absoluteGaloisGroup K) 2).map i.hom) :=
    (continuousCohomologyFunctor R (Field.absoluteGaloisGroup K) 2).map_isIso i.hom
  exact ((ConcreteCategory.bijective_of_isIso
    ((continuousCohomologyFunctor R (Field.absoluteGaloisGroup K) 2).map i.hom)).1.eq_iff'
      (map_zero _)).1 h0

/-- **A class in `H²(G_K, ℤ/n)` that vanishes at all places is zero, if the number field `K`
contains a primitive `n`th root of unity**: here `ℤ/n` stands for any discrete representation `X`
of `G_K` over any ring of scalars, with trivial action and with an additive isomorphism `e` of its
underlying group with `ZMod n`. The restrictions of the class to the completions of `K` at all
places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod {R : Type*} [Ring R]
    [TopologicalSpace R] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {X : TopRep.{0} R (Field.absoluteGaloisGroup K)} [DiscreteTopology X.V]
    (hX : ∀ (g : Field.absoluteGaloisGroup K) (m : X.V), X.ρ g m = m) (e : X.V ≃+ ZMod n)
    {x : continuousCohomology 2 X}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 :=
  eq_zero_of_resMap_completion_eq_zero_of_addEquiv_kummerCoeff
    (((galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n)).trans (muNRepEquivZMod ζ hζ)).trans e.symm)
    (fun g k ↦ by rw [smul_kummerCoeff_eq_self hζ, hX]) hx

/-- **`Sha²(K, ℤ/n) = 0` for a number field `K` that contains a primitive `n`th root of unity**:
Mathlib's Tate–Shafarevich kernel in degree two is trivial for every discrete representation `X` of
`G_K` over `ℤ` with trivial action and underlying group `ZMod n`, for the completions at all places,
finite and infinite. -/
theorem tateShafarevich_two_eq_bot_of_addEquiv_zmod {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {X : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)} [DiscreteTopology X.V]
    (hX : ∀ (g : Field.absoluteGaloisGroup K) (m : X.V), X.ρ g m = m) (e : X.V ≃+ ZMod n) :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K)) X 2 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod hζ hX e
      ((_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx)

variable (K) in
/-- **`Sha²(K, ℤ/2) = 0` for every number field `K`**: Mathlib's Tate–Shafarevich kernel of the
trivial representation `trivialF2 G_K` in degree two is trivial, for the completions at all places,
finite and infinite. -/
theorem tateShafarevich_two_trivialF2_eq_bot :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (trivialF2 (Field.absoluteGaloisGroup K)) 2 = ⊥ :=
  tateShafarevich_two_eq_bot_of_addEquiv_zmod (n := 2) (ζ := (-1 : K))
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) (trivialF2_ρ_apply_apply _) (trivialF2Equiv _)

/-- **A class in `H²(G_K, ℤ/n)` that vanishes at all places is zero, if the number field `K`
contains a primitive `n`th root of unity**: the group `G_K` acts trivially on `ℤ/n`, and the
restrictions of the class to the completions of `K` at all places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_trivialFp {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {x : continuousCohomology 2 (trivialFp n (Field.absoluteGaloisGroup K))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 :=
  eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod hζ (trivialFp_ρ_apply_apply n _)
    (trivialFpEquiv n _).toAddEquiv hx

/-- **A class in `H²(G_K, ℤ/2)` of a number field `K` that vanishes at all places is zero**: the
group `G_K` acts trivially on `ℤ/2`, and the restrictions of the class to the completions of `K` at
all places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_trivialFp_two
    {x : continuousCohomology 2 (trivialFp 2 (Field.absoluteGaloisGroup K))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 :=
  eq_zero_of_resMap_completion_eq_zero_trivialFp (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) hx

/-- **A class in `H²(G_K, ℤ/p)` that vanishes at all places is zero, for a number field `K` and a
prime `p`**: here `ℤ/p` stands for any discrete representation `X` of `G_K` over any ring of
scalars, with trivial action and with an additive isomorphism `e` of its underlying group with
`ZMod p`. No root of unity in `K` is needed. -/
theorem eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod_of_prime {R : Type*} [Ring R]
    [TopologicalSpace R] {p : ℕ} (hp : p.Prime)
    {X : TopRep.{0} R (Field.absoluteGaloisGroup K)} [DiscreteTopology X.V]
    (hX : ∀ (g : Field.absoluteGaloisGroup K) (m : X.V), X.ρ g m = m) (e : X.V ≃+ ZMod p)
    {x : continuousCohomology 2 X}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- `[K(μ_p) : K] ≤ φ(p) < p`, so `p` does not divide it
  have hdeg : ¬ p ∣ Module.finrank K (CyclotomicField p K) := Nat.not_dvd_of_pos_of_lt
    Module.finrank_pos <| (IsCyclotomicExtension.finrank_le_totient (n := p) K
      (CyclotomicField p K)).trans_lt (Nat.totient_lt p hp.one_lt)
  -- over `K(μ_p)` the coefficients are `μ_p`, for which a class that vanishes at all places is zero
  exact NumberField.eq_zero_of_resMap_placeCompletion_eq_zero_of_not_dvd_finrank ∅ hp hdeg
    (fun m ↦ ⟨1, e.injective (by simp)⟩)
    (fun _ hy ↦ eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod
      (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)) (fun _ m ↦ hX _ m) e
      fun w ↦ hy w (Set.notMem_empty _))
    fun v _ ↦ hx v

/-- **A class in `H²(G_K, ℤ/p)` that vanishes at all places is zero, for a number field `K` and a
prime `p`**: the group `G_K` acts trivially on `ℤ/p`, and the restrictions of the class to the
completions of `K` at all places, finite and infinite, vanish. -/
theorem eq_zero_of_resMap_completion_eq_zero_trivialFp_of_prime {p : ℕ} (hp : p.Prime)
    {x : continuousCohomology 2 (trivialFp p (Field.absoluteGaloisGroup K))}
    (hx : ∀ v : GlobalNumberFields.Place K,
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) 2).hom x = 0) :
    x = 0 :=
  eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod_of_prime hp (trivialFp_ρ_apply_apply p _)
    (trivialFpEquiv p _).toAddEquiv hx

/-- **`Sha²(K, ℤ/p) = 0` for a number field `K` and a prime `p`**: Mathlib's Tate–Shafarevich kernel
in degree two is trivial for every discrete representation `X` of `G_K` over `ℤ` with trivial action
and underlying group `ZMod p`, for the completions at all places, finite and infinite. No root of
unity in `K` is needed. -/
theorem tateShafarevich_two_eq_bot_of_addEquiv_zmod_of_prime {p : ℕ} (hp : p.Prime)
    {X : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)} [DiscreteTopology X.V]
    (hX : ∀ (g : Field.absoluteGaloisGroup K) (m : X.V), X.ρ g m = m) (e : X.V ≃+ ZMod p) :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K)) X 2 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    eq_zero_of_resMap_completion_eq_zero_of_addEquiv_zmod_of_prime hp hX e
      ((_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx)

end TauCeti.ClassFieldTheory
