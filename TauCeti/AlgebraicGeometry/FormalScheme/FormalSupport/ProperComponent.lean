/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.ClosedUnion
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.ExpectedCodimension
import TauCeti.RingTheory.CohenMacaulay.Tor

/-!
# Components of the expected codimension of an intersection

Let `i : Y ⟶ X` and `j : Z ⟶ X` be closed immersions of formal schemes, with `Y` a regular immersion
and `Z` Cohen–Macaulay, and suppose that the intersection `Y ∩ Z` is the union of two closed formal
subschemes `W` and `W'`. If `W` has the expected codimension, the sum of those of `Y` and `Z`, at
each of its points, then whatever the codimension of `W'`:

* for `n > 0` the sheaf `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` is formally supported on `W'`, so its restriction
  to `W` is formally supported on `W ∩ W'`;
* hence the class of this restriction vanishes in `K′₀(W) ⧸ K′₀(W ∩ W')`, and the finite Tor class
  of `Y` and `Z` restricts there to `[𝒪_W]`;
* if `X` is regular of finite dimension, the `W`-component of the class of the derived intersection
  of `Y` and `Z`, under the decomposition `TauCeti.FormalScheme.cohK0CokerUnionEquiv` of
  `K′₀(Y ∩ Z) ⧸ K′₀(W ∩ W')`, is `[𝒪_W]`.

In the applications `Y ∩ Z` is the union of a horizontal part `W` of the expected dimension and a
vertical part `W'` on which nothing is known.

## The argument

Let `x` be a point of `W`, and let `R` and `B` be the local rings of `X` and `Z` there. Let
`f₁, …, f_m` be a regular sequence generating the ideal of `Y` in `R`. Let `P` be a prime of `R`
containing the ideals of `Y` and `Z` but not the ideal of `W'`. Then `f₁, …, f_m` generate `K B_P`,
where `K` is the ideal of `W`, and this ideal has height at least `m` by the hypothesis on the
codimension of `W`. As `B_P` is Cohen–Macaulay, the sequence is regular on `B_P`, so
`Tor_n^R(R ⧸ (f₁, …, f_m), B)_P = 0` for `n > 0`. Hence every prime in the support of this Tor
module contains the ideal of `W'`, and a power of this ideal kills the Tor module. At the points
outside `W` the ideal of `W'` is contained in that of `Y ∩ Z`, which kills the Tor sheaves.

It is essential to argue with the primes of the local rings, and not only with the points of `X`. In
`Spf ℤ_p⟦s, t⟧` the closed formal subschemes `V(s, t)` and `V(s, t - p)` have the same underlying
space, a single point, but their intersection is `Spec 𝔽_p`.

The restriction of the Tor sheaf to `W` need not vanish. For a field `k`, in `Spf k⟦x, a, b, c⟧` let
`Y = V(x)` and let `Z` be the complete intersection `V(x - a b, a c)`. Then `Y ∩ Z` is the union of
`W = V(x, b, c)`, of the expected codimension `3`, and `W' = V(x, a)`, of codimension `2`. Here
`Tor₁(𝒪_Y, 𝒪_Z)` is the kernel of multiplication by `a b` on `k⟦a, b, c⟧ ⧸ (a c)`. It is generated
by `c` and isomorphic to `k⟦b, c⟧`, the structure sheaf of `W'`, so its restriction to `W` is the
residue field `k`, which lives on `W ∩ W'`.

## Conventions

The component `W` is given by a closed immersion `k : W ⟶ X` which factors through `Y` and `Z`. The
other component enters only through an ideal sheaf `𝒦` of finite type on `X` with
`ker k * 𝒦 ≤ ker i ⊔ ker j`, which says that `Y ∩ Z` is contained in the union of `W` and `V(𝒦)`.
For `𝒦 = ⊤` the component `W` is all of `Y ∩ Z`, and the first statement says that the higher Tor
sheaves vanish. In that case `TauCeti.FormalScheme.isZero_derivedTor_succ_pushforward_unit` applies
without finiteness hypotheses on the ideal sheaves. The expected codimension is assumed as an
inequality `≤`.

## Main results

* `TauCeti.FormalScheme.stalkIdeal_le_of_mem_support_stalk_derivedTor_succ`: the statement on the
  primes of the local rings.
* `TauCeti.FormalScheme.formallySupported_derivedTor_succ`: for `n > 0`, the sheaf
  `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` is formally supported on `V(𝒦)`. Hence its restriction to `W` is
  formally supported on `W ∩ V(𝒦)`, in the form `k_* k^* Tor_n`
  (`TauCeti.FormalScheme.formallySupported_pushforward_pullback_derivedTor_succ`) and in the form
  `Tor_n ⊗ k_* 𝒪_W`
  (`TauCeti.FormalScheme.formallySupported_derivedTor_succ_tensorObj_pushforward_unit`).
* `TauCeti.FormalScheme.cohK0Coker_mk_of_pullback_tor_succ_eq_zero` and
  `TauCeti.FormalScheme.cohK0Coker_mk_sum_of_pullback_tor_eq_of_tensorUnit`: the classes of the
  restrictions to `W` of the higher Tor sheaves, and the finite Tor class, modulo the classes
  supported on `W ∩ V(𝒦)`.
* `TauCeti.FormalScheme.cohK0PullbackToCoker_derivedIntersectionClass`: the component on `W` of the
  class of the derived intersection.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B, Lemma B.2(ii).
-/

public section

universe w w₁ w₂ u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion (isClosedEmbedding stalkMap_surjective)

namespace TauCeti.FormalScheme

open IdealSheafData

variable {X Y Z W : FormalScheme.{u}} {i : Y ⟶ X} {j : Z ⟶ X} {p : W ⟶ Y} {q : W ⟶ Z} {k : W ⟶ X}
  {𝒦 : X.IdealSheafData} [HasDerivedCategory.{w} X.Modules]

/-! ### The support of the higher Tor sheaves -/

section Stalk

variable [LocallyRingedSpace.IsClosedImmersion i.hom] [LocallyRingedSpace.IsClosedImmersion j.hom]
  [LocallyRingedSpace.IsClosedImmersion k.hom]

/-- **Higher Tor on a component of the expected codimension, on local rings.** Let `Y` and `Z` be
closed formal subschemes of `X` whose intersection contains `W` and is contained in the union of `W`
and `V(𝒦)`. At a point `x` of `W`, suppose that the local ring of `X` is noetherian, `Z` is
Cohen–Macaulay, `Y` is a regular immersion, and the codimension of `W` in `X` is at least the sum of
those of `Y` and `Z`. Then every prime of `𝒪_{X,x}` in the support of the stalk of
`Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)`, for `n > 0`, contains the stalk of `𝒦`. -/
theorem stalkIdeal_le_of_mem_support_stalk_derivedTor_succ (hp : p ≫ i = k) (hq : q ≫ j = k)
    (hW : ker k * 𝒦 ≤ ker i ⊔ ker j) {w : W}
    [IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))]
    [Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
    (hi : IsRegularImmersionAt i (p.hom.base w))
    (hd : localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w) {n : ℕ}
    {P : PrimeSpectrum (X.presheaf.stalk (j.hom.base (q.hom.base w)))}
    (hP : P ∈ Module.support (X.presheaf.stalk (j.hom.base (q.hom.base w)))
      ((Modules.stalkFunctor X (j.hom.base (q.hom.base w))).obj
        (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
          ((Modules.pushforward j).obj (𝟙_ Z.Modules))))) :
    𝒦.stalkIdeal (R := X.sheaf) (j.hom.base (q.hom.base w)) ≤ P.asIdeal := by
  have hx : i.hom.base (p.hom.base w) = j.hom.base (q.hom.base w) :=
    congrArg (fun f : W ⟶ X ↦ f.hom.base w) (hp.trans hq.symm)
  have := isClosedImmersion_hom_of_comp_eq hq
  subst hq
  have : IsNoetherianRing (X.presheaf.stalk (i.hom.base (p.hom.base w))) := by
    rw [hx]
    infer_instance
  obtain ⟨rs, hrs, hrs', hlen⟩ :=
    hi.exists_isRegular_ofList_eq_stalkIdeal_ker (isClosedEmbedding i.hom).isInducing hx
  have hsurj := stalkMap_surjective j.hom (q.hom.base w)
  have hj := stalkIdeal_ker (isClosedEmbedding j.hom).isInducing (q.hom.base w)
  let e := (Ideal.quotEquivOfEq hj).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have := e.symm.isCohenMacaulay
  refine Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ (n := n)
    (R := X.presheaf.stalk (j.hom.base (q.hom.base w))) hrs.toIsWeaklyRegular
    (J := (ker j).stalkIdeal (R := X.sheaf) (j.hom.base (q.hom.base w)))
    (K := (ker (q ≫ j)).stalkIdeal (R := X.sheaf) (j.hom.base (q.hom.base w))) ?_ ?_ ?_
  · rw [hrs', ← SheafOfModules.Submodule.stalkIdeal_sup]
    exact (SheafOfModules.Submodule.stalkIdeal_mul _ _ _).ge.trans
      (SheafOfModules.Submodule.stalkIdeal_mono hW _)
  · -- `ker k` generates the ideal of `W` in the local ring of `Z`
    have h := stalkIdeal_extension (ker (q ≫ j)) j (q.hom.base w)
    rw [extension_ker_comp, stalkIdeal_ker (isClosedEmbedding q.hom).isInducing] at h
    rw [localCodim_comp_of_isClosedImmersion, add_comm, hlen,
      (ENat.addLECancellable_of_ne_top (localCodim_lt_top j _).ne).add_le_add_iff_left,
      localCodim_eq_height_ker_stalkMap (stalkMap_surjective q.hom w)] at hd
    refine hd.trans_eq ((congrArg Ideal.height h).trans ?_)
    have he (r) : e (Ideal.Quotient.mk _ r) = (j.hom.stalkMap (q.hom.base w)).hom r := by
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
        RingHom.quotientKerEquivOfSurjective_apply_mk]
    rw [← e.height_map, Ideal.map_map]
    exact congrArg (fun f ↦ (Ideal.map f _).height) (RingHom.ext he).symm
  · rw [hrs']
    exact (Modules.stalkDerivedTorPushforwardUnitIso i j (j.hom.base (q.hom.base w))
      (n + 1)).toLinearEquiv.support_eq ▸ hP

end Stalk

section Support

variable [IsClosedImmersion i] [IsClosedImmersion j] [LocallyRingedSpace.IsClosedImmersion k.hom]
  [X.sheaf.IsCoherentRing] [𝒦.toSheafOfModules.IsFiniteType]
  [hX : ∀ w, IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
  (hp : p ≫ i = k) (hq : q ≫ j = k) (hW : ker k * 𝒦 ≤ ker i ⊔ ker j)
  (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
  (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w)

include hp hq hW hi hd

/-- **Higher Tor sheaves in the presence of a component of the expected codimension.** Let `Y` and
`Z` be closed formal subschemes of `X`, where `𝒪_X` is coherent, whose intersection contains `W` and
is contained in the union of `W` and `V(𝒦)`, with `𝒦` of finite type. Suppose that at every point of
`W` the local ring of `X` is noetherian, for instance because `X` is locally noetherian, `Z` is
Cohen–Macaulay, `Y` is a regular immersion, and the codimension of `W` in `X` is at least the sum of
those of `Y` and `Z`. Then `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` is formally supported on `V(𝒦)` for all
`n > 0`. -/
theorem formallySupported_derivedTor_succ (n : ℕ) :
    𝒦.formallySupported (((derivedTor X.Modules (n + 1)).obj
      ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Modules))) := by
  have : ((Modules.pushforward i).obj (𝟙_ Y.Modules)).IsFinitePresentation :=
    ((Coh.pushforward i).obj (𝟙_ Y.Coh)).property
  have : ((Modules.pushforward j).obj (𝟙_ Z.Modules)).IsFinitePresentation :=
    ((Coh.pushforward j).obj (𝟙_ Z.Coh)).property
  refine formallySupported_iff_forall_exists_stalkIdeal_pow_le.2 fun x ↦ ?_
  by_cases hx : x ∈ Set.range k.hom.base
  · obtain ⟨w, hw⟩ := hx
    obtain rfl : j.hom.base (q.hom.base w) = x :=
      (congrArg (fun f : W ⟶ X ↦ f.hom.base w) hq).trans hw
    have : Module.Finite (X.presheaf.stalk (j.hom.base (q.hom.base w)))
        ((Modules.stalkFunctor X (j.hom.base (q.hom.base w))).obj
          (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
            ((Modules.pushforward j).obj (𝟙_ Z.Modules)))) :=
      SheafOfModules.finite_stalk (R := X.sheaf) _ _
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ ((hX w).noetherian _)
    rw [← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
    exact fun P hP ↦ stalkIdeal_le_of_mem_support_stalk_derivedTor_succ hp hq hW (hi w) (hd w)
      ((Module.mem_support_iff_of_finite (R := X.presheaf.stalk _)).2 hP)
  · -- outside `W` the ideal sheaf of `W` is the unit ideal, so `𝒦` lies in the ideal of `Y ∩ Z`
    have hF := SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le.1
      (hW.trans (ker_sup_ker_le_annihilator_derivedTor i j (𝟙_ Y.Modules) (𝟙_ Z.Modules) (n + 1))) x
    rw [SheafOfModules.Submodule.stalkIdeal_mul, stalkIdeal_ker_eq_top k
      ((isClosedEmbedding k.hom).isClosed_range.closure_eq.symm ▸ hx), Ideal.top_mul] at hF
    exact ⟨1, (pow_one _).trans_le hF⟩

/-- **Higher Tor sheaves restricted to a component of the expected codimension** (Zhang, Lemma
B.2(ii)). In the situation of `TauCeti.FormalScheme.formallySupported_derivedTor_succ`, in
particular for `𝒦` of finite type, the restriction of `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` to `W` is formally
supported on `W ∩ V(𝒦)` for all `n > 0`. It need not be zero. -/
theorem formallySupported_pushforward_pullback_derivedTor_succ (n : ℕ) :
    (ker k ⊔ 𝒦).formallySupported ((Modules.pushforward k).obj ((Modules.pullback k).obj
      (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Modules))))) := by
  rw [formallySupported_sup]
  exact ⟨formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le _,
    𝒦.formallySupported.prop_of_epi ((Modules.pullbackPushforwardAdjunction k).unit.app _)
      (formallySupported_derivedTor_succ hp hq hW hi hd n)⟩

/-- **Higher Tor sheaves on a component of the expected codimension**, in the form
`Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) ⊗ k_* 𝒪_W`: for `𝒦` of finite type, this sheaf is formally supported on
`W ∩ V(𝒦)` for all `n > 0`, in the situation of
`TauCeti.FormalScheme.formallySupported_derivedTor_succ`. -/
theorem formallySupported_derivedTor_succ_tensorObj_pushforward_unit (n : ℕ) :
    (ker k ⊔ 𝒦).formallySupported
      (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Modules)) ⊗
          (Modules.pushforward k).obj (𝟙_ W.Modules)) := by
  rw [sup_comm]
  exact formallySupported_sup_tensorObj (formallySupported_derivedTor_succ hp hq hW hi hd n)
    (formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le _)

end Support

/-! ### The class modulo the other component -/

section Class

variable {T W₀ : FormalScheme.{u}} {m : T ⟶ X} {l : W ⟶ T} (c : W₀ ⟶ W)
  [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion m] [IsClosedImmersion l]
  [IsClosedImmersion c] [X.sheaf.IsCoherentRing]
  [∀ w, IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
  [W₀.IsLocallyNoetherian] [CompactSpace W₀] [W.IsLocallyNoetherian] [EssentiallySmall.{w₁} W.Coh]
  (hp : p ≫ i = l ≫ m) (hq : q ≫ j = l ≫ m)
  (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
  (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim (l ≫ m) w)

include hp hq hi hd

/-- **Higher Tor vanishes modulo the other component.** In the situation of
`TauCeti.FormalScheme.formallySupported_derivedTor_succ`, let `T` be a closed formal subscheme of
`X` containing `W`. So `W ⊆ Y ∩ Z` has at least the expected codimension in `X`, the sum of those of
`Y` and `Z`, and `Y ∩ Z` is contained in the union of `W` and `V(𝒦)`, with `𝒦` of finite type. Let
`W₀` be a quasi-compact closed formal subscheme of `W` such that modules on `T` formally supported
on `W ∩ V(𝒦)` are formally supported on `W₀`, for instance `W₀ = W ∩ V(𝒦)`. Then the class of the
restriction of `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` to `W` vanishes in `K′₀(W) ⧸ K′₀(W₀)` for all `n > 0`. One
can take `T = X`, or for `T` the whole intersection `Y ∩ Z`. -/
theorem cohK0Coker_mk_of_pullback_tor_succ_eq_zero [𝒦.toSheafOfModules.IsFiniteType]
    (hW : ker (l ≫ m) * 𝒦 ≤ ker i ⊔ ker j)
    (hV : (ker l ⊔ 𝒦.extension m).formallySupported ≤ (ker (c ≫ l)).formallySupported) (n : ℕ) :
    ((.of ((Coh.pullback (l ≫ m)).obj (((Coh.tor X (n + 1)).obj
      ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj ((Coh.pushforward j).obj (𝟙_ Z.Coh)))) : CohK0 W) :
        CohK0Coker c) = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).2
    (of_mem_range_cohK0Pushforward_of_formallySupported_pushforward c l hV _
      (formallySupported_extension_of_pushforward m ?_))
  have h := formallySupported_pushforward_pullback_derivedTor_succ hp hq hW hi hd n
  rw [formallySupported_sup] at h
  exact 𝒦.formallySupported.prop_of_iso ((Modules.pushforwardComp l m).app _).symm h.2

/-- **The Tor class modulo the other component.** In the situation of
`TauCeti.FormalScheme.cohK0Coker_mk_of_pullback_tor_succ_eq_zero`, let `s` be a finite set of
degrees containing `0`. Then the finite Tor class `∑ n ∈ s, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]`,
restricted to `W`, is `[𝒪_W]` in `K′₀(W) ⧸ K′₀(W₀)`. No finiteness of the dimension of `X` is
needed. -/
theorem cohK0Coker_mk_sum_of_pullback_tor_eq_of_tensorUnit [𝒦.toSheafOfModules.IsFiniteType]
    (hW : ker (l ≫ m) * 𝒦 ≤ ker i ⊔ ker j)
    (hV : (ker l ⊔ 𝒦.extension m).formallySupported ≤ (ker (c ≫ l)).formallySupported)
    {s : Finset ℕ} (hs : 0 ∈ s) :
    ((∑ n ∈ s, (-1 : ℤ) ^ n • .of ((Coh.pullback (l ≫ m)).obj (((Coh.tor X n).obj
      ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj ((Coh.pushforward j).obj (𝟙_ Z.Coh)))) : CohK0 W) :
        CohK0Coker c) = ((.of (𝟙_ W.Coh) : CohK0 W) : CohK0Coker c) := by
  rw [← QuotientAddGroup.mk'_apply, map_sum, Finset.sum_eq_single_of_mem 0 hs fun n _ hn ↦ ?_,
    pow_zero, one_smul, AbelianK0.of_congr (Coh.pullbackTorZeroPushforwardUnitIso hp hq),
    QuotientAddGroup.mk'_apply]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [map_zsmul, QuotientAddGroup.mk'_apply,
    cohK0Coker_mk_of_pullback_tor_succ_eq_zero c hp hq hi hd hW hV, smul_zero]

omit [∀ w, IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))] in
/-- **The component of the expected codimension of a derived intersection.** Let `Y` and `Z` be
noetherian closed formal subschemes of a regular formal scheme `X` of finite dimension whose
structure sheaf is coherent, and let `T` be a noetherian closed formal subscheme of `X` containing
`Y ∩ Z` which is the union of `W` and `W'`. Suppose that `W` is contained in `Y ∩ Z`, and that at
each point of `W` the formal scheme `Z` is Cohen–Macaulay, `Y` is a regular immersion, and the
codimension of `W` is at least the sum of those of `Y` and `Z`. Then the class of the derived
intersection of `Y` and `Z` in `K′₀(T)` restricts to `[𝒪_W]` in `K′₀(W) ⧸ K′₀(W₀)`, where modules
formally supported on `W ∩ W'` are formally supported on `W₀ ⊆ W`. By
`TauCeti.FormalScheme.cohK0CokerUnionEquiv_mk`, this restriction is the component on `W` of the
decomposition of `K′₀(T)` modulo `K′₀(W₀)`. -/
theorem cohK0PullbackToCoker_derivedIntersectionClass {W' : FormalScheme.{u}} [X.IsRegular]
    [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
    [T.IsLocallyNoetherian] [CompactSpace T] [EssentiallySmall.{w₂} T.Coh] (hX : X.dim < ⊤)
    (h : ker m ≤ ker i ⊔ ker j) (l' : W' ⟶ T) [IsClosedImmersion l'] (hmul : ker l' * ker l = ⊥)
    (hV : (ker l ⊔ ker l').formallySupported ≤ (ker (c ≫ l)).formallySupported) :
    cohK0PullbackToCoker c l hmul hV (derivedIntersectionClass hX i j m h : CohK0 T) =
      ((.of (𝟙_ W.Coh) : CohK0 W) : CohK0Coker c) := by
  have hW : ker (l ≫ m) * ker (l' ≫ m) ≤ ker i ⊔ ker j := by
    refine (le_ker_iff_extension_eq_bot.2 ?_).trans h
    rw [extension_mul, extension_ker_comp, extension_ker_comp, mul_comm, hmul]
  obtain ⟨d, hdim⟩ := dim_lt_top_iff.1 hX
  rw [derivedIntersectionClass_eq_sum hX i j m h (s := Finset.range (d + 1)) fun n hn ↦
      isZero_derivedTor_of_dim_le hdim _ _ (by simpa using hn),
    ← cohK0Coker_mk_sum_of_pullback_tor_eq_of_tensorUnit c hp hq hi hd hW
      (by rwa [extension_ker_comp]) (Finset.mem_range.2 d.succ_pos),
    ← QuotientAddGroup.mk'_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul, map_zsmul, cohK0PullbackToCoker_of, QuotientAddGroup.mk'_apply]
  exact congrArg (fun x : CohK0 W ↦ (-1 : ℤ) ^ n • (x : CohK0Coker c))
    (AbelianK0.of_congr ((Coh.pullbackComp l m).app _))

end Class

end TauCeti.FormalScheme
