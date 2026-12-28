/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Fibres of Serre fibrations over a simply connected base

Let `p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations and `f : E ⟶ E'` a map over `B`. If `f`
induces homology isomorphisms on all fibres, it induces one on the total spaces, over any base
(`TauCeti.TopCat.isIso_singularHomologyMap_of_commSq`). This file proves the converse over a simply
connected base: if `f` induces isomorphisms `Hq(E; R) ≅ Hq(E'; R)` for `q ≤ k` and an epimorphism
for `q = k + 1`, then it induces isomorphisms `Hq(p⁻¹(b); R) ≅ Hq(p'⁻¹(b); R)` on every fibre for
`q ≤ k` (`TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton`, and
`TauCeti.TopCat.isIso_singularHomologyMap_fiberMap` for a map over a weak homotopy equivalence of
bases). Taking `p'` to be the identity, a homology isomorphism `p` with simply connected target has
fibres with the homology of a point. This is a case of Zeeman's comparison theorem for the Serre
spectral sequences of `p` and `p'`.

The base must be simply connected: the inclusion of a point in the Poincaré homology sphere with a
point removed is an integral homology isomorphism of spaces over the latter, but its homotopy fibre
is not connected.

## Proof

The proof does not use spectral sequences. Over a simply connected CW complex `B`, argue by strong
induction on `q`, writing `E_n` for the part of `E` over the `n`-skeleton.

* The map `Hₘ(Eₙ, Eₙ₋₁) ⟶ Hₘ(E'ₙ, E'ₙ₋₁)` is the direct sum over the `n`-cells of the maps on
  `Hₘ₋ₙ` of fibres (`TauCeti.TopCat.isIso_singularHomologyMap_preimagePairMap`), so by induction it
  is an isomorphism for `m < n + q`.
* By the five lemma for the subspaces of these pairs, the statement that `f` induces an isomorphism
  on `Hq` and an epimorphism on `Hq+1` descends from `Eₙ` to `Eₙ₋₁` for `n ≥ 3`, and then the
  statement that it induces an isomorphism on `Hq` descends to `E₁`.
* Since `B` is simply connected, its `1`-skeleton is nullhomotopic in `B`, that is, its inclusion
  factors through the contractible path space of `B`. The pullback of `p` to that path space has the
  homology of the fibre, so on `Hq` the map of fibres is a retract of the map of the parts over the
  `1`-skeleton
  (`TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton_of_comp_eq`).

Over an arbitrary simply connected base, pull back along a CW approximation, and move the fibre
along a path to a point in its image.

## References

* E. C. Zeeman, *A proof of the comparison theorem for spectral sequences*, Proc. Cambridge Philos.
  Soc. 53 (1957), 57–62.
* J. McCleary, *A User's Guide to Spectral Sequences*, Second Edition, Cambridge University Press,
  2001, Theorem 3.26.
-/

public section

noncomputable section

universe w u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

/-! ### Descent along the skeletal filtration -/

section Pairs

variable {R : Type w} [Ring R] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) {S T : Set B} (hST : S ⊆ T)
  (q : ℕ)

/-- If a map `f` over `B` induces an epimorphism on `Hq` over `T` and on `Hq+1` of the pair of the
parts over `S ⊆ T`, and a monomorphism on `Hq` of that pair, it induces an epimorphism on `Hq`
over `S`. -/
private theorem epi_singularHomologyMap_preimageMap_of_pair
    (hrel' : Epi (TopPair.singularHomologyMap (TopCat.Hom.preimagePairMap f hf hST) M (q + 1)))
    (hT : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf T)))
    (hrel : Mono (TopPair.singularHomologyMap (TopCat.Hom.preimagePairMap f hf hST) M q)) :
    Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf S)) := by
  have := TopPair.epi_homologyMap_snd_of_epi M (TopCat.Hom.preimagePairMap f hf hST) q hrel'
    (by rwa [TopCat.Hom.preimagePairMap_fst, ← singularHomologyFunctor_obj_map]) hrel
  rwa [TopCat.Hom.preimagePairMap_snd, ← singularHomologyFunctor_obj_map] at this

/-- If a map `f` over `B` induces an epimorphism on `Hq+1` and an isomorphism on `Hq` over `T`, and
an isomorphism on `Hq+1` and a monomorphism on `Hq` of the pair of the parts over `S ⊆ T`, it
induces an isomorphism on `Hq` over `S`. -/
private theorem isIso_singularHomologyMap_preimageMap_of_pair
    (hT' : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj M).map
      (f.preimageMap hf T)))
    (hrel' : IsIso (TopPair.singularHomologyMap (TopCat.Hom.preimagePairMap f hf hST) M (q + 1)))
    (hT : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf T)))
    (hrel : Mono (TopPair.singularHomologyMap (TopCat.Hom.preimagePairMap f hf hST) M q)) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf S)) := by
  have := TopPair.isIso_homologyMap_snd_of_isIso M (TopCat.Hom.preimagePairMap f hf hST) q
    (by rwa [TopCat.Hom.preimagePairMap_fst, ← singularHomologyFunctor_obj_map]) hrel'
    (by rwa [TopCat.Hom.preimagePairMap_fst, ← singularHomologyFunctor_obj_map]) hrel
  rwa [TopCat.Hom.preimagePairMap_snd, ← singularHomologyFunctor_obj_map] at this

/-- Over the whole base, the restriction of `f` to preimages is `f`, as an arrow. -/
private theorem prop_singularHomologyMap_preimageMap_iff (P : MorphismProperty (ModuleCat.{u} R))
    [P.RespectsIso] (hS : S = univ) :
    P (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf S)) ↔
    P (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map f) := by
  have h : p ⁻¹' S = univ := by rw [hS, preimage_univ]
  have h' : p' ⁻¹' S = univ := by rw [hS, preimage_univ]
  exact P.arrow_mk_iso_iff (Functor.mapArrow _ |>.mapIso
    (Arrow.isoMk (f := Arrow.mk (f.preimageMap hf S)) (g := Arrow.mk f)
      (p.preimageIsoOfEqUniv h) (p'.preimageIsoOfEqUniv h')
      (f.preimageMap_comp_preimageIsoOfEqUniv_hom hf h h').symm))

end Pairs

section Skeleta

variable [T2Space B] [CWComplex (univ : Set B)] (hp : serreFibrations p)
  (hp' : serreFibrations p') (R : Type u) [Ring R]
include hp hp'

/-- **Descent to the `1`-skeleton.** Let `f` be a map over a CW complex `B` of Serre fibrations
which induces an isomorphism on `Hq` and an epimorphism on `Hq+1`, and isomorphisms on `Hₘ` of all
fibres for `m < q`. Then `f` induces an isomorphism on `Hq` of the parts over the `1`-skeleton
`skeletonLT _ 2` of `B`. -/
private theorem isIso_singularHomologyMap_preimageMap_skeletonLT_two (hf : f ≫ p' = p) (q : ℕ)
    (hq : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map f))
    (hq' : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
      (ModuleCat.of R R)).map f))
    (hfib : ∀ b, ∀ m < q, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
      m).obj (ModuleCat.of R R)).map (f.preimageMap hf {b}))) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map
        (f.preimageMap hf (skeletonLT (univ : Set B) ((2 : ℕ) : ℕ∞) : Set B))) := by
  let M := ModuleCat.of R R
  have hsub (n : ℕ) := skeletonLT_subset_skeletonLT_succ (univ : Set B) n
  -- By the hypothesis on the fibres, `f` is an isomorphism on `Hₘ(Eₙ, Eₙ₋₁)` for `m < n + q`.
  have hrel (n m : ℕ) (hm : m < n + q) : IsIso (TopPair.singularHomologyMap
      (TopCat.Hom.preimagePairMap f hf (hsub n)) M m) :=
    isIso_singularHomologyMap_preimagePairMap hp hp' R hf n m fun j i hi ↦ hfib _ i (by lia)
  let P (n : ℕ) : Prop := IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
      q).obj M).map (f.preimageMap hf (skeletonLT (univ : Set B) (n : ℕ∞) : Set B))) ∧
    Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj M).map
      (f.preimageMap hf (skeletonLT (univ : Set B) (n : ℕ∞) : Set B)))
  -- Descent from `Eₙ` to `Eₙ₋₁`, for `n ≥ 3`.
  have step (n : ℕ) (hn : 3 ≤ n) (h : P (n + 1)) : P n :=
    ⟨isIso_singularHomologyMap_preimageMap_of_pair M hf (hsub n) q h.2
        (hrel n (q + 1) (by lia)) h.1 ((hrel n q (by lia)).mono_of_iso),
      epi_singularHomologyMap_preimageMap_of_pair M hf (hsub n) (q + 1)
        (hrel n (q + 2) (by lia)).epi_of_iso h.2 (hrel n (q + 1) (by lia)).mono_of_iso⟩
  -- The start of the descent: `(E, Eₙ)` has no homology in degrees at most `n`.
  have start : P (q + 3) := by
    have hST := skeletonLT_mono (C := (univ : Set B)) (le_top : ((q + 2 : ℕ) : ℕ∞) + 1 ≤ ⊤)
    have hz (m : ℕ) (hm : m ≤ q + 2) : IsIso (TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf hST) M m) :=
      (isZero_singularHomology_preimage_skeletonLT hp R le_top (by lia)).isIso
        (isZero_singularHomology_preimage_skeletonLT hp' R le_top (by lia)) _
    have htop : (skeletonLT (univ : Set B) ⊤ : Set B) = univ := skeletonLT_top
    have h₁ := (prop_singularHomologyMap_preimageMap_iff M hf q (.isomorphisms _) htop).2 hq
    have h₂ := (prop_singularHomologyMap_preimageMap_iff M hf (q + 1) (.epimorphisms _) htop).2 hq'
    exact ⟨isIso_singularHomologyMap_preimageMap_of_pair M hf hST q h₂ (hz (q + 1) (by lia)) h₁
        (hz q (by lia)).mono_of_iso,
      epi_singularHomologyMap_preimageMap_of_pair M hf hST (q + 1)
        (hz (q + 2) (by lia)).epi_of_iso h₂ (hz (q + 1) (by lia)).mono_of_iso⟩
  have h₃ : P 3 := Nat.decreasingInduction' (motive := P) (m := 3) (n := q + 3)
    (fun n _ hn h ↦ step n hn h) (by lia) start
  exact isIso_singularHomologyMap_preimageMap_of_pair M hf (hsub 2) q h₃.2
    (hrel 2 (q + 1) (by lia)) h₃.1 (hrel 2 q (by lia)).mono_of_iso

/-- The converse comparison theorem over a simply connected CW complex, by induction on the
degree. -/
private theorem isIso_singularHomologyMap_preimageMap_singleton_of_cwComplex
    [SimplyConnectedSpace B] (hf : f ≫ p' = p) (k : ℕ)
    (hiso : ∀ q ≤ k, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map f))
    (hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R R)).map f)) (q : ℕ) (hq : q ≤ k) (b : B) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
      q).obj (ModuleCat.of R R)).map (f.preimageMap hf {b})) := by
  induction q using Nat.strong_induction_on generalizing b with | _ q ih =>
  let S : Set B := (skeletonLT (univ : Set B) ((2 : ℕ) : ℕ∞) : Set B)
  have hS : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map (f.preimageMap hf S)) := by
    refine isIso_singularHomologyMap_preimageMap_skeletonLT_two hp hp' R hf q (hiso q hq) ?_
      fun b m hm ↦ ih m hm (by lia) b
    rcases hq.eq_or_lt with rfl | hq
    · exact hepi
    · have := hiso (q + 1) hq
      infer_instance
  have hSne : S.Nonempty := (nonempty_skeletonLT_one ⟨b, mem_univ b⟩).mono
    (skeletonLT_mono (by norm_num))
  -- `B` is simply connected, so its `1`-skeleton is nullhomotopic in `B`: its inclusion lifts to
  -- the space of paths of `B` ending at `b`, which is contractible.
  let ι : C(S, B) := ContinuousMap.subtypeVal S
  have hnull : ((ContinuousMap.id B).comp ι).Homotopic (.const S b) := by
    refine homotopic_const_of_subsingleton_homotopyGroup (C := S) b ?_ _
    rintro n ⟨j, hj⟩
    have hn : n + 1 < 2 := by
      simpa only [skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] using hj
    exact subsingleton_homotopyGroup_of_lt_two b hn
  obtain ⟨l⟩ := MappingPathFiber.nonempty_lift_iff.2 hnull
  let g : _root_.TopCat.of (MappingPathFiber (ContinuousMap.id B) b) ⟶ B :=
    _root_.TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id B) b)
  obtain ⟨c, hc⟩ := (MappingPathFiber.nonempty_projFiber_iff (ContinuousMap.id B) b b).2 (.refl b)
  have := isIso_singularHomologyMap_preimageMap_singleton_of_comp_eq hp hp' (ModuleCat.of R R) q hf
    g (_root_.TopCat.ofHom l.val)
    (by rw [← _root_.TopCat.ofHom_comp, l.property]) hSne hS c
  have hc' : g c = b := (_root_.TopCat.ofHom_apply _ c).trans hc
  rwa [hc'] at this

end Skeleta

/-! ### Arbitrary simply connected bases -/

/-- **The converse comparison theorem for Serre fibrations over a simply connected base.** Let `p`
and `p'` be Serre fibrations over a simply connected space `B`, and `f` a map over `B`. If `f`
induces isomorphisms on `Hq(-; R)` of the total spaces for `q ≤ k` and an epimorphism for
`q = k + 1`, then it induces isomorphisms `Hq(p⁻¹(b); R) ≅ Hq(p'⁻¹(b); R)` for every `b` and
`q ≤ k`. -/
theorem isIso_singularHomologyMap_preimageMap_singleton [SimplyConnectedSpace B]
    (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u) [Ring R] (hf : f ≫ p' = p)
    (k : ℕ)
    (hiso : ∀ q ≤ k, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map f))
    (hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R R)).map f)) (q : ℕ) (hq : q ≤ k) (b : B) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
      q).obj (ModuleCat.of R R)).map (f.preimageMap hf {b})) := by
  -- Pull back along a CW approximation `g : ΓB ⟶ B`; on total spaces this changes nothing.
  let g := sigmaCWApproximationMap B
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  have : SimplyConnectedSpace (sigmaCWApproximation B) :=
    ((hg.isNConnected 2).simplyConnectedSpace_iff le_rfl).2 inferInstance
  let H (m : ℕ) := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
    (ModuleCat.of R R)
  have e (m : ℕ) : Arrow.mk ((H m).map (_root_.TopCat.pullbackMapOfCompEq g hf)) ≅
      Arrow.mk ((H m).map f) :=
    have h : IsIso ((H m).map (_root_.TopCat.pullbackSnd g p)) :=
      (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap _ m
    have h' : IsIso ((H m).map (_root_.TopCat.pullbackSnd g p')) :=
      (isWeakHomotopyEquivalence_pullbackSnd hp' hg).isIso_singularHomologyMap _ m
    Arrow.isoMk (asIso ((H m).map (_root_.TopCat.pullbackSnd g p)))
      (asIso ((H m).map (_root_.TopCat.pullbackSnd g p')))
      ((CommSq.mk (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackSnd g hf)).map (H m)).w.symm
  have := isIso_singularHomologyMap_preimageMap_singleton_of_cwComplex
    (mem_serreFibrations_pullbackFst hp g) (mem_serreFibrations_pullbackFst hp' g) R
    (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) k
    (fun q hq ↦ ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (e q)).2 (hiso q hq))
    (((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (e (k + 1))).2 hepi) q hq
  -- Every point of `B` is joined by a path to one in the image of `g`, and the base change along
  -- the path sees the fibres over both ends.
  obtain ⟨b', ⟨γ⟩⟩ := hg.exists_joined b
  have h := this b'
  rw [TopCat.Hom.preimageMap_pullbackMapOfCompEq] at h
  let i : _root_.TopCat.of (ULift.{u} unitInterval) ⟶ B :=
    _root_.TopCat.ofHom ⟨fun t ↦ γ t.down, by fun_prop⟩
  have h' : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
      q).obj (ModuleCat.of R R)).map (f.preimageMap hf {g b'})) := by
    simpa only [Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] using h
  have hc : ContractibleSpace (ULift.{u} unitInterval) := Homeomorph.ulift.contractibleSpace
  have h₀ := isIso_singularHomologyMap_pullbackMapOfCompEq_iff hp hp' (ModuleCat.of R R) q hf i ⟨0⟩
  have h₁ := isIso_singularHomologyMap_pullbackMapOfCompEq_iff hp hp' (ModuleCat.of R R) q hf i ⟨1⟩
  have e₀ : i ⟨0⟩ = g b' := by simp [i]
  have e₁ : i ⟨1⟩ = b := by simp [i]
  rw [e₀] at h₀
  rw [e₁] at h₁
  exact h₁.1 (h₀.2 h')

/-- **The converse comparison theorem for Serre fibrations, over a weak homotopy equivalence.** Let
`f : E ⟶ E'` be a map of Serre fibrations `p : E ⟶ B` and `p' : E' ⟶ B'` over a weak homotopy
equivalence `g : B ⟶ B'`, with `B` simply connected. If `f` induces isomorphisms on `Hq(-; R)` for
`q ≤ k` and an epimorphism for `q = k + 1`, then it induces isomorphisms
`Hq(p⁻¹(b); R) ≅ Hq(p'⁻¹(g b); R)` for every `b` and `q ≤ k`. The converse, over any base, is
`TauCeti.TopCat.isIso_singularHomologyMap_of_commSq`. -/
theorem isIso_singularHomologyMap_fiberMap [SimplyConnectedSpace B] {B' : _root_.TopCat.{u}}
    {p' : E' ⟶ B'} {g : B ⟶ B'} (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u)
    [Ring R] (sq : CommSq f p p' g) (hg : g.hom.IsWeakHomotopyEquivalence) (k : ℕ)
    (hiso : ∀ q ≤ k, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map f))
    (hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R R)).map f)) (q : ℕ) (hq : q ≤ k) (b : B) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).map (sq.fiberMap b)) := by
  let H (m : ℕ) := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
    (ModuleCat.of R R)
  -- `f` is a map over `B` to the base change of `p'`, followed by a weak homotopy equivalence.
  have h₂ (m : ℕ) : IsIso ((H m).map (_root_.TopCat.pullbackSnd g p')) :=
    (isWeakHomotopyEquivalence_pullbackSnd hp' hg).isIso_singularHomologyMap (ModuleCat.of R R) m
  have hH (m : ℕ) : (H m).map sq.pullbackLift ≫ (H m).map (_root_.TopCat.pullbackSnd g p') =
      (H m).map f := by rw [← (H m).map_comp, sq.pullbackLift_comp_pullbackSnd]
  have := isIso_singularHomologyMap_preimageMap_singleton hp (mem_serreFibrations_pullbackFst hp' g)
    R sq.pullbackLift_comp_pullbackFst k
    (fun m hm ↦ (isIso_comp_right_iff _ ((H m).map (_root_.TopCat.pullbackSnd g p'))).1
      (by rw [hH]; exact hiso m hm))
    ((epi_comp_iff_of_isIso _ ((H (k + 1)).map (_root_.TopCat.pullbackSnd g p'))).1
      (by rw [hH]; exact hepi)) q hq b
  rw [← sq.preimageMap_pullbackLift_comp_fiberPullbackFstIso_hom b, Functor.map_comp]
  infer_instance

end TauCeti.TopCat
