/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic

import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.Kummer.Ramification

/-!
# Admissible moduli and ramification

Let `L/K` be a finite abelian extension of number fields and `𝔪` a modulus of `K` admissible for
`L/K`. This file shows that the exponents of the conductor of `L/K` are its local conductor
exponents, so that `𝔪` bounds them, and, in particular, that every prime of `K` ramified in `L`
divides `𝔪`, and that every real place of `K` ramified in `L` belongs to `𝔪`, while the unramified
real places can be left out of the conductor. Conversely, an extension unramified at every finite
prime admits every modulus carrying its ramified real places; this identifies the extensions
admitting the trivial and the narrow modulus.

Let `v` be a finite place of `K` and `w` a place of `L` above it. The class of the idele
concentrated at `v` with component `u ∈ K_vˣ` is a norm from `C_L` exactly when its global Artin
symbol is trivial. By local–global compatibility (`globalArtinMap_local`) that symbol is the local
Artin symbol of `u`, and for an abelian extension the local Artin symbols that vanish are exactly
the norms from `L_w` (`localArtinAt_eq_one_iff_mem_normGroup`). So that class is a norm exactly
when `u` is a norm from `L_w` (`ofAdicCompletion_mem_range_ideleClassNormMap_iff`). Since the
exponent of `v` in the conductor is read off from these classes
(`exponent_abelianConductor_le_iff`), it is the conductor exponent of `L_w/K_v`
(`exponent_abelianConductor`). As `𝔪` is a multiple of the conductor, the conductor exponent of
`L_w/K_v` is at most the exponent of `v` in `𝔪`
(`IsAdmissibleModulus.conductorExponent_le_exponent`).

The same argument applies to the fixed field of a subgroup `H ≤ Gal(L/K)`. Its idele class at
`v` is a norm exactly when the local Artin symbol of `u`, an element of the decomposition group
`D_w ≅ Gal(L_w/K_v)`, lies in `H`. By local reciprocity this happens exactly when `u` is a norm
from the fixed field of `H ∩ D_w` in `L_w` (`mem_normGroup_fixedField_iff`,
`ofAdicCompletion_mem_range_ideleClassNormMap_fixedField_iff`). Hence the exponent of `v` in the
conductor of the fixed field of `H` is the local conductor exponent of the fixed field of
`H ∩ D_w` (`exponent_abelianConductor_fixedField`). For `H = ker χ` this is the Artin conductor
exponent `f(χ|_{D_w})` (`conductorExponent_fixedField_ker`,
`exponent_abelianConductor_fixedField_ker`).

If `v` is not in the support of `𝔪`, then its exponent in `𝔪` is `0`, so every unit of `K_v` is a
norm from `L_w`. By the unramified criterion of local class field theory
(`conductorExponent_eq_zero_iff`), `L_w/K_v` is unramified, and since the local ramification
index is the global one, so is `w` over `v`
(`IsAdmissibleModulus.isUnramifiedAt_of_notMem_support`). Contrapositively, a prime of `K` below
a ramified prime of `L` lies in the support of every admissible modulus
(`IsAdmissibleModulus.mem_support_of_ramified`). Equivalently, the support of an admissible
modulus contains the primes dividing the relative discriminant
(`IsAdmissibleModulus.ramifiedSupport_subset_support`); this applies in particular to the conductor
`abelianConductor K L`, which is admissible. Conversely, at a place `v` unramified in `L` the
conductor exponent of `L_w/K_v` vanishes, so the support of the conductor consists exactly of the
ramified places (`notMem_support_abelianConductor_iff`).

At an infinite place `v` of `K` outside the real places of `𝔪`, the idele class that is `-1` at
`v` lies in the ray subgroup of `𝔪`, hence is a norm, so its global Artin symbol vanishes. By
`globalArtinMap_infiniteLocal` that symbol is the local Artin symbol of `-1` at `v`, so `-1` is a
norm from `L_w` for a place `w` of `L` above `v` (`infiniteLocalArtinAt_eq_one_iff_mem_normGroup`).
If `w` were ramified, `L_w/K_v` would be `ℂ/ℝ`, whose norms are positive. Hence `w` is unramified
(`IsAdmissibleModulus.isUnramified_of_forall_ne`).

Conversely, at an infinite place `v` of `K` unramified in `L`, the local Artin symbols vanish, so
every idele class concentrated at `v` is a norm
(`ofCompletion_mem_range_ideleClassNormMap_of_isUnramifiedIn`). A congruence idele for the
conductor with `v` removed becomes a congruence idele for the conductor after its component at `v`
is divided out, so dropping an unramified real place from the conductor leaves an admissible
modulus. Together, a real place of `K` lies in the conductor of `L/K` exactly when it ramifies in
`L` (`mem_infinitePart_abelianConductor_iff`), the archimedean counterpart of
`exponent_abelianConductor`.

Conversely (`isAdmissibleModulus_of_isUnramifiedAt`), suppose that `L/K` is Galois and unramified
at every finite prime, and that the infinite places of `L` above the infinite places of `K`
outside the real places of `𝔪` are unramified. The finite components of a congruence idele `x`
for `𝔪` are units, so their local Artin symbols vanish at the unramified finite places
(`localArtinAt_eq_one_of_normalizedValuation_eq_one`). Its components at the real places of `𝔪`
are positive, and the places above the other infinite places are unramified, so its archimedean
local Artin symbols vanish too. By the local–global character formula, the global Artin symbol
of the class of `x` vanishes (`globalArtinMap_eq_zero_of_forall_eq_one`), that is, the class is a
norm. In particular, for `L/K` abelian, the trivial modulus is admissible exactly
when `L/K` is unramified at every finite prime and at every infinite place
(`isAdmissibleModulus_one_iff`), and the modulus `narrowModulus K` carrying every real place is
admissible exactly when `L/K` is unramified at every finite prime
(`isAdmissibleModulus_narrowModulus_iff`). These describe the abelian extensions contained in the
Hilbert class field and in the narrow Hilbert class field.

The abelian hypothesis cannot be dropped. By norm limitation, the norm group of `ℚ(∛2)/ℚ` is the
whole idele class group, so the trivial modulus is admissible for it, although `2` and `3` ramify.

The bounds on ramification show that certain elements of `K` are not `n`-th powers in `L`. If a real
place of `K` is not in `𝔪`, it stays real in `L`, so `-1` is not a square in `L`
(`IsAdmissibleModulus.sq_ne_neg_one`). If a prime `v` of `K` does not divide `𝔪`, it is unramified
in `L`, so `L` contains no `n`-th root of an element `e ∈ 𝓞 K` for which such a root would make `v`
ramify. For `n ≠ 1` this is the case if `e ≡ r ^ n` modulo `v` but not modulo `v²`, for some
`r ∈ 𝓞 K` with `n r ∈ v` (`IsAdmissibleModulus.pow_ne_algebraMap`). If `v` divides `𝔪` and `K`
contains the `n`-th roots of unity, the bound on the conductor still gives a condition: if `e` is an
`n`-th power in `L`, the norm-residue symbol `(u, e)_v` of degree `n` is trivial on all units `u`
whose depth is at least the exponent of `v` in `𝔪` (`IsAdmissibleModulus.normResidueSymbol_eq_one`).

## Main results

* `TauCeti.ClassFieldTheory.ofAdicCompletion_mem_range_ideleClassNormMap_iff`: the class of an
  idele concentrated at `v` is a norm from `L` exactly when its component is a norm from `L_w`.
* `TauCeti.ClassFieldTheory.exponent_abelianConductor`: the exponent of `v` in the conductor of
  `L/K` is the conductor exponent of `L_w/K_v`.
* `TauCeti.ClassFieldTheory.exponent_abelianConductor_fixedField`: the exponent of `v` in the
  conductor of the fixed field of `H ≤ Gal(L/K)` is the local conductor exponent of the fixed
  field of the corresponding subgroup of `Gal(L_w/K_v)`.
* `TauCeti.ClassFieldTheory.exponent_abelianConductor_fixedField_ker`: the exponent of `v` in the
  conductor of a character `χ` of `Gal(L/K)` is the Artin conductor exponent of the restriction of
  `χ` to `Gal(L_w/K_v)`.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.conductorExponent_le_exponent`: the conductor
  exponent of `L_w/K_v` is at most the exponent of `v` in an admissible modulus.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramifiedAt_of_notMem_support`: a prime of `L`
  over a place outside the support of an admissible modulus is unramified.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.mem_support_of_ramified`: a prime of `K` below a
  ramified prime of `L` lies in the support of every admissible modulus.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramifiedAway`: the same, for every prime of
  `L` above a place outside the support, in the form taken by the ideal-theoretic Artin map.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramifiedAt_of_integralIdealsPrimeTo`: the
  same, for every prime of `L` above a prime ideal of `K` prime to `𝔪`.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.ramifiedSupport_subset_support`: the ramified
  support of `L/K` is contained in the support of every admissible modulus.
* `TauCeti.ClassFieldTheory.notMem_support_abelianConductor_iff`: a finite place lies outside the
  support of the conductor of `L/K` exactly when it is unramified in `L`.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramified_of_forall_ne`: an infinite place of
  `L` over an infinite place outside the real places of an admissible modulus is unramified.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.sq_ne_neg_one`: if some real place is not in an
  admissible modulus, then `-1` is not a square in `L`.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.pow_ne_algebraMap`: a criterion, at a place `v`
  outside the support of an admissible modulus, for an element of `𝓞 K` not to be an `n`-th power
  in `L`.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.normResidueSymbol_eq_one`: the symbol `(u, e)_v` is
  trivial if `e` is an `n`-th power in `L` and the depth of `u` is at least the exponent of `v` in
  an admissible modulus.
* `TauCeti.ClassFieldTheory.ofCompletion_mem_range_ideleClassNormMap_of_isUnramifiedIn`: the class
  of an idele concentrated at an infinite place unramified in `L` is a norm from `L`.
* `TauCeti.ClassFieldTheory.mem_infinitePart_abelianConductor_iff`: a real place lies in the
  conductor of `L/K` exactly when it ramifies in `L`.
* `TauCeti.ClassFieldTheory.isAdmissibleModulus_of_isUnramifiedAt`: an extension unramified at
  every finite prime admits every modulus carrying its ramified real places.
* `TauCeti.ClassFieldTheory.isAdmissibleModulus_one_iff`: the trivial modulus is admissible
  exactly for extensions unramified at every finite and every infinite place.
* `TauCeti.ClassFieldTheory.isAdmissibleModulus_narrowModulus_iff`: the narrow modulus is
  admissible exactly for extensions unramified at every finite prime.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V (the conductor of an abelian extension).
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6, and Chapter VII, §11.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter VI, §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L] {𝔪 : Modulus K}

section LocalConductor

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- **Idele classes concentrated at one place that are norms.** For an abelian extension `L/K`, a
finite place `v` of `K` and a place `w` of `L` above it, the class of the idele concentrated at
`v` with component `u` is a norm from `L` exactly when `u` is a norm from `L_w`. -/
theorem ofAdicCompletion_mem_range_ideleClassNormMap_iff (u : (v.adicCompletion K)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) ∈
        (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      u ∈ normGroup (v.adicCompletion K) (w.adicCompletion L) := by
  rw [← globalArtinMap_eq_zero_iff K L IsSepClosed.lift, globalArtinMap_local, ofMul_eq_zero,
    localArtinAt_eq_one_iff_mem_normGroup v w]

/-- **The exponents of the conductor are the local conductor exponents.** For an
abelian extension `L/K`, a finite place `v` of `K` and a place `w` of `L` above it, the exponent
of `v` in the conductor of `L/K` is the conductor exponent of `L_w/K_v`. -/
theorem exponent_abelianConductor :
    (abelianConductor K L).exponent v =
      conductorExponent (v.adicCompletion K) (w.adicCompletion L) :=
  eq_of_forall_ge_iff fun n ↦ by
    rw [exponent_abelianConductor_le_iff, conductorExponent_le_iff]
    exact forall₂_congr fun u _ ↦ ofAdicCompletion_mem_range_ideleClassNormMap_iff v w u

open _root_.IntermediateField TauCeti.LocalFieldsRamification
open scoped Pointwise

/-- **Idele classes concentrated at one place that are norms from a subextension.** Let `L/K` be
abelian, `H` a subgroup of `Gal(L/K)`, `v` a finite place of `K` and `w` a place of `L` above it.
The class of the idele concentrated at `v` with component `u` is a norm from the fixed field of
`H` exactly when `u` is a norm from the fixed field in `L_w` of the subgroup of `Gal(L_w/K_v)`
corresponding to `H` under the decomposition group of `w`. -/
theorem ofAdicCompletion_mem_range_ideleClassNormMap_fixedField_iff (H : Subgroup Gal(L/K))
    (u : (v.adicCompletion K)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) ∈
        (ideleClassNormMap K (fixedField H) :
          IdeleClassGroup (𝓞 (fixedField H)) (fixedField H) →* IdeleClassGroup (𝓞 K) K).range ↔
      u ∈ normGroup (v.adicCompletion K) (fixedField (H.comap
        ((MulAction.stabilizer Gal(L/K) w.asIdeal).subtype.comp
          (HeightOneSpectrum.decompositionEquiv v w).symm.toMonoidHom))) := by
  have := IsAbelianGalois.tower_bot K (fixedField H) L
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Group.Abelianization.of ρ =
      normResidue (v.adicCompletion K) (w.adicCompletion L) u :=
    QuotientGroup.mk_surjective _
  -- Both sides say that the local Artin symbol of `u`, an element of the decomposition group of
  -- `w`, lies in `H`.
  rw [mem_normGroup_fixedField_iff _ hρ, ← globalArtinMap_eq_zero_iff K _ IsSepClosed.lift,
    globalArtinMap_local, ofMul_eq_zero, ← localArtinAt_comp v (fixedField H).val,
    MonoidHom.comp_apply, localArtinAt_eq_map_normResidue v w, ← hρ, Group.Abelianization.map_of,
    Group.Abelianization.map_of, IntermediateField.restrictNormalHom_val,
    Subgroup.abelianization_of_restrictNormalHom_fixedField_eq_one_iff, Subgroup.mem_comap]

/-- **The conductor of a subextension at a finite place.** Let `L/K` be abelian, `H` a subgroup
of `Gal(L/K)`, `v` a finite place of `K` and `w` a place of `L` above it. The exponent of `v` in
the conductor of the fixed field of `H` is the conductor exponent of the fixed field in `L_w` of
the subgroup of `Gal(L_w/K_v)` corresponding to `H` under the decomposition group of `w`. -/
theorem exponent_abelianConductor_fixedField (H : Subgroup Gal(L/K)) :
    (abelianConductor K (fixedField H)).exponent v =
      conductorExponent (v.adicCompletion K) (fixedField (H.comap
        ((MulAction.stabilizer Gal(L/K) w.asIdeal).subtype.comp
          (HeightOneSpectrum.decompositionEquiv v w).symm.toMonoidHom))) :=
  eq_of_forall_ge_iff fun n ↦ by
    rw [exponent_abelianConductor_le_iff, conductorExponent_le_iff]
    exact forall₂_congr fun u _ ↦
      ofAdicCompletion_mem_range_ideleClassNormMap_fixedField_iff v w H u

/-- **The conductor of a character at a finite place is a local Artin conductor.** Let `L/K` be
abelian, `χ` a homomorphism on `Gal(L/K)`, `v` a finite place of `K` and `w` a place of `L` above
it. The exponent of `v` in the conductor of the fixed field of `ker χ` is the Artin conductor
exponent of `χ` restricted to `Gal(L_w/K_v)`, the decomposition group of `w`. -/
theorem exponent_abelianConductor_fixedField_ker {A : Type*} [MulOneClass A]
    (χ : Gal(L/K) →* A) :
    (abelianConductor K (fixedField χ.ker)).exponent v =
      artinConductorExponent (v.adicCompletion K) (w.adicCompletion L)
        (χ.comp ((MulAction.stabilizer Gal(L/K) w.asIdeal).subtype.comp
          (HeightOneSpectrum.decompositionEquiv v w).symm.toMonoidHom)) := by
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
  rw [exponent_abelianConductor_fixedField v w, MonoidHom.comap_ker,
    conductorExponent_fixedField_ker]

end LocalConductor

namespace IsAdmissibleModulus

/-- **An admissible modulus bounds the local conductors.** For an abelian extension `L/K`, a
modulus `𝔪` admissible for `L/K`, a finite place `v` of `K` and a place `w` of `L` above it, the
conductor exponent of `L_w/K_v` is at most the exponent of `v` in `𝔪`. -/
theorem conductorExponent_le_exponent (h : IsAdmissibleModulus K L 𝔪)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    conductorExponent (v.adicCompletion K) (w.adicCompletion L) ≤ 𝔪.exponent v :=
  (exponent_abelianConductor v w).symm.trans_le <|
    Modulus.exponent_mono ((isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).1 h) v

/-- **Primes outside an admissible modulus are unramified.** For an abelian extension `L/K` and a
modulus `𝔪` admissible for `L/K`, every prime of `L` above a finite place `v` of `K` outside the
support of `𝔪` is unramified over `K`. -/
theorem isUnramifiedAt_of_notMem_support (h : IsAdmissibleModulus K L 𝔪)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have hc : conductorExponent (v.adicCompletion K) (w.adicCompletion L) = 0 :=
    Nat.eq_zero_of_le_zero <| (h.conductorExponent_le_exponent v w).trans_eq <|
      not_not.1 (mt (Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).2 hv)
  rw [conductorExponent_eq_zero_iff, isUnramified_iff_ramificationIndex_eq_one,
    HeightOneSpectrum.ramificationIndex_adicCompletion] at hc
  exact Ideal.ramificationIdx_eq_one_iff.1 hc

/-- **Ramified primes divide every admissible modulus.** For an abelian extension `L/K` and a
modulus `𝔪` admissible for `L/K`, a finite place `v` of `K` below a prime of `L` ramified over `K`
lies in the support of `𝔪`. -/
theorem mem_support_of_ramified (h : IsAdmissibleModulus K L 𝔪) (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (hQ : ¬ Algebra.IsUnramifiedAt (𝓞 K) Q) :
    v ∈ 𝔪.support := by
  by_contra hv
  exact hQ (h.isUnramifiedAt_of_notMem_support hv
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩)

/-- **An admissible modulus bounds the ramification.** For an abelian extension `L/K` and a
modulus `𝔪` admissible for `L/K`, every prime of `L` above a finite place of `K` outside the
support of `𝔪` is unramified over `K`. This is the unramifiedness hypothesis of the
ideal-theoretic Artin map `NumberFieldArithmetic.artinHomAway` for the excluded set `𝔪.support`. -/
theorem isUnramifiedAway (h : IsAdmissibleModulus K L 𝔪) :
    ∀ v : HeightOneSpectrum (𝓞 K), v ∉ 𝔪.support →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q :=
  fun v hv Q _ _ ↦ not_not.1 fun hQ ↦ hv (h.mem_support_of_ramified v Q hQ)

/-- **Primes prime to an admissible modulus are unramified.** For an abelian extension `L/K` and a
modulus `𝔪` admissible for `L/K`, every prime of `L` above a prime ideal of `K` prime to `𝔪` is
unramified over `K`. -/
theorem isUnramifiedAt_of_integralIdealsPrimeTo (h : IsAdmissibleModulus K L 𝔪)
    (I : integralIdealsPrimeTo 𝔪)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  obtain ⟨hI, hS⟩ := Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.property)
  have : (I : Ideal (𝓞 K)).IsPrime := Ideal.isPrime_of_liesOver Q _
  let v : HeightOneSpectrum (𝓞 K) := ⟨I, inferInstance, hI⟩
  have : Q.LiesOver v.asIdeal := ‹Q.LiesOver (I : Ideal (𝓞 K))›
  exact h.isUnramifiedAway v (fun hv ↦ hS v hv dvd_rfl) Q

/-- **The ramified support lies in the support of every admissible modulus.** For an abelian
extension `L/K`, every prime of `K` dividing the relative discriminant of `L/K` divides every
modulus admissible for `L/K`, in particular the conductor `abelianConductor K L`. -/
theorem ramifiedSupport_subset_support (h : IsAdmissibleModulus K L 𝔪) :
    TauCeti.NumberField.ramifiedSupport K L ⊆ 𝔪.support := fun v hv ↦ by
  rw [TauCeti.NumberField.mem_ramifiedSupport,
    dvd_relDiscr_iff_exists_not_isUnramifiedAt] at hv
  obtain ⟨⟨Q, _, _⟩, hQ⟩ := hv
  exact h.mem_support_of_ramified v Q hQ

/-- **Infinite places outside an admissible modulus are unramified.** For an abelian extension
`L/K` and a modulus `𝔪` admissible for `L/K`, every infinite place of `L` above an infinite place
`v` of `K` that is not one of the real places of `𝔪` is unramified over `K`: if `v` is real, the
places of `L` above it are real. -/
theorem isUnramified_of_forall_ne (h : IsAdmissibleModulus K L 𝔪) {v : InfinitePlace K}
    (hv : ∀ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) ≠ v) (w : InfinitePlace L)
    [w.LiesOver v] :
    w.IsUnramified K := by
  by_contra hw
  have hw' : w.IsRamified K := hw
  have hvR : v.IsReal := hw'.liesOver_isReal_under w v
  -- The idele class that is `-1` at `v` satisfies the conditions of `𝔪`, so its global Artin
  -- symbol, which is the local Artin symbol of `-1` at `v`, vanishes.
  have hArt := (globalArtinMap_eq_zero_iff K L IsSepClosed.lift _).2
    (isAdmissibleModulus_iff.1 h (ofCompletion_mem_raySubgroup hv (-1)))
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, ofMul_eq_zero,
    infiniteLocalArtinAt_eq_one_iff_mem_normGroup v w,
    InfinitePlace.Completion.mem_normGroup_iff_of_isRamified hw' hvR] at hArt
  norm_num at hArt

/-- If a real place of `K` does not divide a modulus admissible for `L/K`, then `-1` is not a square
in `L`: the place stays real in `L`. -/
theorem sq_ne_neg_one (h : IsAdmissibleModulus K L 𝔪)
    {w : {w : InfinitePlace K // w.IsReal}} (hw : w ∉ 𝔪.infinitePart) (x : L) : x ^ 2 ≠ -1 := by
  intro hx
  obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := K) (K := L) w
  have : w'.LiesOver (w : InfinitePlace K) := ⟨congrArg Subtype.val hw'⟩
  have hreal := (h.isUnramified_of_forall_ne (fun v hv hvw ↦ hw ((Subtype.ext hvw : v = w) ▸ hv))
    w').liesOver_isReal_over w' (w : InfinitePlace K) w.property
  have := isTotallyComplex_of_sq_ratCast_of_neg (x := x) (r := -1) (by simp [hx]) (by norm_num)
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w') hreal

/-- Let `v` be a prime not dividing a modulus admissible for `L/K`, and let `n ≠ 1`. If `e ≡ r ^ n`
modulo `v` but not modulo `v²`, and `n r ∈ v`, then `e` is not an `n`-th power in `L`: the prime `v`
is unramified in `L`. -/
theorem pow_ne_algebraMap (h : IsAdmissibleModulus K L 𝔪) {n : ℕ} (hn : n ≠ 1)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) {e r : 𝓞 K}
    (hr : (n : 𝓞 K) * r ∈ v.asIdeal) (he : e - r ^ n ∈ v.asIdeal)
    (he2 : e - r ^ n ∉ v.asIdeal ^ 2) (x : 𝓞 L) : x ^ n ≠ algebraMap (𝓞 K) (𝓞 L) e := fun hx ↦ by
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  exact NumberField.not_isUnramifiedAt_of_pow_eq_of_sub_pow_notMem_sq hn hx hr he he2 Q
    (h.isUnramifiedAway v hv Q)

/-- **Norm-residue symbols with an `n`-th power in an extension of bounded conductor.** Let the
modulus `𝔪` be admissible for the abelian extension `L/K`, and let `e ∈ Kˣ` be an `n`-th power in
`L`. At a finite place `v` the symbol `(u, e)_v` of degree `n` is trivial for every unit `u` of
`K_v` whose depth is at least the exponent of `v` in `𝔪`: such a `u` is a norm from the completions
of `L`, hence from the field generated by an `n`-th root of `e`. -/
theorem normResidueSymbol_eq_one (h : IsAdmissibleModulus K L 𝔪) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] {v : HeightOneSpectrum (𝓞 K)} {u : (v.adicCompletion K)ˣ}
    (hu : u ∈ unitFiltration (v.adicCompletion K) (𝔪.exponent v)) {e : Kˣ} {x : L}
    (hx : x ^ n = algebraMap K L e) :
    normResidueSymbol (v.adicCompletion K) n u
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) e) = 1 := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have hβ : algebraMap L (w.adicCompletion L) x ^ n = algebraMap (v.adicCompletion K)
      (w.adicCompletion L)
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) e) := by
    rw [← map_pow, hx, Units.coe_map, MonoidHom.coe_ofClass, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  exact (normResidueSymbol_eq_one_iff_mem_normGroup_adjoin _ _ hβ).2 <|
    (IntermediateField.val _).normGroup_le_normGroup <|
      (conductorExponent_le_iff _ _).1 (h.conductorExponent_le_exponent v w) hu

end IsAdmissibleModulus

/-- **The conductor is supported at the ramified primes.** For an abelian extension `L/K`, a
finite place `v` of `K` lies outside the support of the conductor `abelianConductor K L` exactly
when every prime of `L` above `v` is unramified over `K`. -/
theorem notMem_support_abelianConductor_iff {v : HeightOneSpectrum (𝓞 K)} :
    v ∉ (abelianConductor K L).support ↔ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  refine ⟨fun hv Q _ _ ↦ (isAdmissibleModulus_abelianConductor K L).isUnramifiedAway v hv Q,
    fun h ↦ ?_⟩
  -- The exponent of `v` is the conductor exponent of `L_w / K_v` at a prime `w` above `v`, and
  -- it vanishes because `w` is unramified.
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQv
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := h Q hQ.isPrime hQv
  rw [Modulus.mem_support_iff_exponent_ne_zero, not_not, exponent_abelianConductor v w,
    conductorExponent_eq_zero_iff, isUnramified_iff_ramificationIndex_eq_one,
    HeightOneSpectrum.ramificationIndex_adicCompletion]
  exact Ideal.ramificationIdx_eq_one_iff.2 this

/-! ### Unramified extensions -/

omit [IsAbelianGalois K L] in
/-- **Unramified extensions admit every modulus carrying their ramified real places.** Let `L/K`
be a finite Galois extension of number fields that is unramified at every finite prime, and let
`𝔪` be a modulus such that every infinite place of `L` above an infinite place of `K` outside the
real places of `𝔪` is unramified. Then `𝔪` is admissible for `L/K`. -/
theorem isAdmissibleModulus_of_isUnramifiedAt [IsGalois K L]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hinf : ∀ v : InfinitePlace K, (∀ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) ≠ v) →
      ∀ (w : InfinitePlace L) [w.LiesOver v], w.IsUnramified K) :
    IsAdmissibleModulus K L 𝔪 := by
  refine isAdmissibleModulus_iff.2 fun c hc ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
  -- Every finite component of `x` is a unit, and `L` is unramified at every finite place, so the
  -- local Artin symbols of `x` at the finite places vanish.
  have hfin' (v : HeightOneSpectrum (𝓞 K)) : localArtinAt K L v (v.ideleFiniteCoord x) = 1 := by
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have := hfin w
    refine localArtinAt_eq_one_of_normalizedValuation_eq_one _ w <|
      (normalizedValuation_eq_one_iff _).2 <| (mem_unitFiltration_zero _).1 ?_
    exact unitFiltration_antitone (Nat.zero_le _)
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx _)
  -- At a real place of `𝔪` the component of `x` is positive; at any other infinite place the
  -- places of `L` above are unramified. Either way the local Artin symbol vanishes.
  have hinf' (v : InfinitePlace K) : infiniteLocalArtinAt K L v (v.ideleInfiniteCoord x) = 1 := by
    by_cases hv : ∃ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) = v
    · obtain ⟨v', hv', rfl⟩ := hv
      exact infiniteLocalArtinAt_eq_one_of_pos v'.property
        ((mem_ideleCongruenceSubgroup_iff.1 hx).2.2 v' hv')
    · push Not at hv
      obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
      exact infiniteLocalArtinAt_eq_one_of_isUnramified _ w (hinf _ hv w) _
  -- By the local–global character formula, the global Artin symbol of the class of `x` vanishes.
  rw [QuotientGroup.mk'_apply, ← globalArtinMap_eq_zero_iff K L IsSepClosed.lift]
  exact globalArtinMap_eq_zero_of_forall_eq_one K L _ hfin' hinf'

/-- **The trivial modulus is admissible exactly for unramified extensions.** For an abelian
extension `L/K` of number fields, the trivial modulus is admissible for `L/K` exactly when `L/K`
is unramified at every finite prime and at every infinite place. -/
theorem isAdmissibleModulus_one_iff :
    IsAdmissibleModulus K L (Modulus.one K) ↔
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L := by
  refine ⟨fun h ↦ ⟨fun w ↦ h.isUnramifiedAt_of_notMem_support (v := w.under (𝓞 K)) (by simp) w,
    ⟨fun w ↦ h.isUnramified_of_forall_ne (v := w.comap (algebraMap K L)) (by simp) w⟩⟩,
    fun ⟨hfin, hinf⟩ ↦ ?_⟩
  exact isAdmissibleModulus_of_isUnramifiedAt hfin fun _ _ w _ ↦ hinf.isUnramified w

/-- **The narrow modulus is admissible exactly for extensions unramified at the finite primes.**
For an abelian extension `L/K` of number fields, the modulus `narrowModulus K`, trivial at the
finite places and carrying every real place, is admissible for `L/K` exactly when `L/K` is
unramified at every finite prime. -/
theorem isAdmissibleModulus_narrowModulus_iff :
    IsAdmissibleModulus K L (narrowModulus K) ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  refine ⟨fun h w ↦ h.isUnramifiedAt_of_notMem_support (v := w.under (𝓞 K)) (by simp) w,
    fun hfin ↦ isAdmissibleModulus_of_isUnramifiedAt hfin fun v hv w _ ↦ ?_⟩
  -- A place of `K` outside the narrow modulus is complex, so the places above it are unramified.
  have hvC : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun hvR ↦
    hv ⟨v, hvR⟩ (mem_narrowModulus_infinitePart _) rfl
  rw [InfinitePlace.isUnramified_iff, InfinitePlace.LiesOver.comap_eq w v]
  exact Or.inr hvC

/-! ### The real places of the conductor -/

/-- **Idele classes concentrated at an unramified infinite place are norms.** If every place of
`L` above the infinite place `v` of `K` is unramified, then the class of every idele concentrated
at `v` is a norm from `L`. -/
theorem ofCompletion_mem_range_ideleClassNormMap_of_isUnramifiedIn {v : InfinitePlace K}
    (hv : v.IsUnramifiedIn L) (u : v.Completionˣ) :
    IdeleClassGroup.ofCompletion (𝓞 K) K v u ∈
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  rw [← globalArtinMap_eq_zero_iff K L IsSepClosed.lift, IdeleClassGroup.ofCompletion_apply,
    globalArtinMap_infiniteLocal, ofMul_eq_zero]
  exact infiniteLocalArtinAt_eq_one_of_isUnramified _ w (hv w rfl) u

/-- **A real place lies in the conductor exactly when it ramifies.** For a finite abelian extension
`L/K` of number fields, a real place `w` of `K` belongs to the infinite part of the conductor of
`L/K` exactly when some place of `L` above `w` is complex, that is, ramified over `K`. -/
theorem mem_infinitePart_abelianConductor_iff (w : {w : InfinitePlace K // w.IsReal}) :
    w ∈ (abelianConductor K L).infinitePart ↔ ¬ (w : InfinitePlace K).IsUnramifiedIn L := by
  classical
  refine ⟨fun hw hunr ↦ ?_, fun hram ↦ ?_⟩
  · -- Dropping `w` from the conductor leaves an admissible modulus.
    set 𝔣 := abelianConductor K L
    let 𝔪 : Modulus K := ⟨𝔣.finitePart, 𝔣.finitePart_ne_bot, 𝔣.infinitePart.erase w⟩
    -- Its ray classes are ray classes of `𝔣`, which are norms, times idele classes concentrated
    -- at `w`, which are norms since `w` is unramified.
    have h𝔪 : IsAdmissibleModulus K L 𝔪 := by
      refine isAdmissibleModulus_iff.2 ((raySubgroup_erase_le_sup_range_ofCompletion 𝔣 w).trans
        (sup_le (isAdmissibleModulus_iff.1 (isAdmissibleModulus_abelianConductor K L)) ?_))
      rintro _ ⟨u, rfl⟩
      exact ofCompletion_mem_range_ideleClassNormMap_of_isUnramifiedIn hunr u
    have := (Modulus.dvd_iff.1 ((isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).1 h𝔪)).2 hw
    exact (Finset.mem_erase.1 this).1 rfl
  · -- A real place outside an admissible modulus is unramified.
    by_contra hw
    refine hram fun v hv ↦ ?_
    have : v.LiesOver (w : InfinitePlace K) := hv ▸ inferInstance
    exact (isAdmissibleModulus_abelianConductor K L).isUnramified_of_forall_ne
      (fun w' hw' heq ↦ hw ((Subtype.ext heq : w' = w) ▸ hw')) v

end TauCeti.ClassFieldTheory
