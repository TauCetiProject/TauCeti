/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy

/-!
# Transport of twisting chain systems along families of chains

Let `S` be a twisting chain system (`TauCeti.TwistingChainSystem`) on spaces `M x y` with
associative composition maps `ι`, and let `h x y` be chains of `M x y` of cohomological degree
`ind y - ind x`, vanishing between generators of equal index. A homotopy from `S` to a twisting
chain system `S'` with chains `h` (`TauCeti.TwistingChainSystem.Homotopy`) is the equation

`∂ h x y = s x y - s' x y + Σ_z ι_* (s x z × h z y)
  + Σ_z (-1) ^ (ind x - ind z - 1) • ι_* (h x z × s' z y)`.

Read as a formula for `s' x y`, its right-hand side only involves the chains `s' z y` with
`ind z < ind x`. So it defines `s'` by induction on the index, and the resulting family satisfies
the twisting equation again: the **transport** of `S` along `h`
(`TauCeti.TwistingChainSystem.transport`), with chains

`s' x y = s x y - ∂ h x y + Σ_z ι_* (s x z × h z y)
  + Σ_z (-1) ^ (ind x - ind z - 1) • ι_* (h x z × s' z y)`

(`TauCeti.TwistingChainSystem.transport_chain`). By construction `h` is a homotopy from `S` to its
transport (`TauCeti.TwistingChainSystem.homotopyTransport`), and the transport is the only twisting
chain system to which `h` is a homotopy from `S`
(`TauCeti.TwistingChainSystem.Homotopy.eq_transport`). The twisting equation is proved by
induction on the index of the source: on the generators of smaller index the transport is already
a twisting chain system, so the boundary of the continuation sum can be computed by
`TauCeti.cubicalChainDifferential_continuationChainSum_of_eq_add`, read on those generators.

The transport changes each chain by a boundary and by images of the composition maps. So when the
composition maps take values in subspaces `A x y` and `S` represents classes `μ x y` of
`H_{ind x - ind y - 1}(M x y, A x y)`, its transport represents the same classes
(`TauCeti.TwistingChainSystem.IsRepresenting.transport`). For the compactified trajectory spaces
of a Morse function, or the moduli spaces of Floer trajectories, these are the representing chain
systems of Barraud and Cornea. Pushed forward along multiplicative evaluation maps into the Moore
loops of a space, the homotopy gives a continuation cocycle between the two Barraud–Cornea cocycles
(`TauCeti.TwistingChainSystem.Homotopy.continuationCocycle`), which is invertible since `h`
vanishes between generators of equal index
(`TauCeti.TwistingChainSystem.Homotopy.isUnit_continuationCocycle`). So the twisted complexes of
`S` and of its transport are isomorphic through a continuation isomorphism, which need not be the
identity.

The basic instance replaces one chain by a homologous one. For a chain `c` of `M x₀ y₀` of
dimension `ind x₀ - ind y₀`, the transport along the family supported at `(x₀, y₀)` with value `c`
(`TauCeti.TwistingChainSystem.transportSingle`) has chain `s x₀ y₀ - ∂ c` at `(x₀, y₀)`
(`TauCeti.TwistingChainSystem.transportSingle_chain_self`). The other chains change only at the
pairs `(x, y)` with `ind x₀ ≤ ind x` and `ind y ≤ ind y₀`
(`TauCeti.TwistingChainSystem.transportSingle_chain_of_lt`), through which a broken trajectory can
pass `(x₀, y₀)`. Without these corrections the replaced family is in general no longer a twisting
chain system: the twisting equation of a pair `(x, y₀)` contains the product of `s x x₀` with the
replaced chain.

## Main definitions

* `TauCeti.TwistingChainSystem.transport`: the transport of a twisting chain system along a family
  of chains.
* `TauCeti.TwistingChainSystem.homotopyTransport`: the homotopy from a twisting chain system to its
  transport.
* `TauCeti.TwistingChainSystem.transportSingle`: the transport along a family supported at one
  pair, and `TauCeti.TwistingChainSystem.homotopyTransportSingle`, the homotopy to it.

## Main results

* `TauCeti.TwistingChainSystem.transport_chain`: the defining equation of the transport.
* `TauCeti.TwistingChainSystem.Homotopy.eq_transport`: a homotopy vanishing between generators of
  equal index determines its target, which is the transport along its chains.
* `TauCeti.TwistingChainSystem.IsRepresenting.transport`,
  `TauCeti.TwistingChainSystem.IsRepresenting.transportSingle`: the transport of a representing
  chain system represents the same classes.
* `TauCeti.TwistingChainSystem.transportSingle_chain_self`,
  `TauCeti.TwistingChainSystem.transportSingle_chain_of_lt`: replacing one chain by a homologous
  one, and the pairs whose chains are unchanged.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti

open NormalizedCubicalChain

section Transport

/-- On a finite set graded by `ind`, comparing indices is well founded. -/
private theorem wellFounded_ind_lt {P : Type*} [Finite P] (ind : P → ℤ) :
    WellFounded fun z x : P ↦ ind z < ind x :=
  haveI : IsTrans P fun z x ↦ ind z < ind x := ⟨fun _ _ _ ↦ lt_trans⟩
  haveI : Std.Irrefl fun z x : P ↦ ind z < ind x := ⟨fun _ ↦ lt_irrefl _⟩
  Finite.wellFounded_of_trans_of_irrefl _

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R]

/-- A sum over the generators of index less than `t` is the sum over all generators, when the
summand vanishes at the others. -/
private theorem sum_subtype_ind_lt {A : Type*} [AddCommMonoid A] (t : ℤ) (f : P → A)
    (hf : ∀ z, t ≤ ind z → f z = 0) : ∑ z : {z // ind z < t}, f z.val = ∑ z, f z := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z ↦ ind z < t) f,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {z // ¬ind z < t}))
      fun z _ ↦ hf z.val (not_lt.1 z.property), add_zero]

/-- A graded family of chains satisfying the twisting equation at the pairs whose source has index
less than `t`, as a twisting chain system on the generators of index less than `t`. -/
private def TwistingChainSystem.restrictLt (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1)) (t : ℤ)
    (hst : ∀ x, ind x < t → ∀ y,
      cubicalChainDifferential (M x y) R (s x y) = twistingChainSum ind ι R s x y) :
    TwistingChainSystem (fun z : {z // ind z < t} ↦ ind z.val) (fun z w v ↦ ι z.val w.val v.val)
      R where
  chain z w := s z.val w.val
  mem_graded z w := hs z.val w.val
  twisting z w := by
    rw [hst z.val z.property w.val, twistingChainSum_def, twistingChainSum_def]
    -- The generators `v` of index at least `t` contribute nothing, as `s z v` vanishes.
    refine (sum_subtype_ind_lt t (fun v ↦ (ind z.val - ind v).negOnePow •
      cubicalChainSumPairing R (ι z.val v w.val) (s z.val v) (s v w.val)) fun v hv ↦ ?_).symm
    rw [eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hs z.val v), map_zero,
      LinearMap.zero_apply, smul_zero]

namespace TwistingChainSystem

variable (S : TwistingChainSystem ind ι R) {h : ∀ x y, normalizedCubicalChainAlgebra (M x y) R}

/-- The chains of the transport of `S` along `h`, by well-founded recursion on the index of the
source. -/
private def transportChain (h : ∀ x y, normalizedCubicalChainAlgebra (M x y) R) :
    ∀ x y, normalizedCubicalChainAlgebra (M x y) R :=
  (wellFounded_ind_lt ind).fix (C := fun x ↦ ∀ y, normalizedCubicalChainAlgebra (M x y) R)
    fun x rec y ↦ S.chain x y - cubicalChainDifferential (M x y) R (h x y) +
      ∑ z, cubicalChainSumPairing R (ι x z y) (S.chain x z) (h z y) +
      ∑ z, (ind x - ind z - 1).negOnePow • cubicalChainSumPairing R (ι x z y) (h x z)
        (if hz : ind z < ind x then rec z hz y else 0)

/-- The recursion defining the transport, unfolded once. -/
private theorem transportChain_eq_dite (x y : P) :
    transportChain S h x y = S.chain x y - cubicalChainDifferential (M x y) R (h x y) +
      ∑ z, cubicalChainSumPairing R (ι x z y) (S.chain x z) (h z y) +
      ∑ z, (ind x - ind z - 1).negOnePow • cubicalChainSumPairing R (ι x z y) (h x z)
        (if ind z < ind x then transportChain S h z y else 0) := by
  rw [transportChain, WellFounded.fix_eq]
  simp only [dite_eq_ite]

variable (hh : ∀ x y, h x y ∈ cubicalChainGrading (M x y) R (ind y - ind x))
  (hh₀ : ∀ x y, ind x = ind y → h x y = 0)

omit [Fintype P] in
include hh hh₀ in
/-- The chain `h x z` vanishes unless `ind z < ind x`. -/
private theorem eq_zero_of_le {x z : P} (hxz : ind x ≤ ind z) : h x z = 0 :=
  hxz.lt_or_eq.elim (fun hlt ↦ eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hh x z))
    (hh₀ x z)

include hh hh₀ in
/-- The continuation sum with `h` in the middle only depends on the chains `s' z y` with
`ind z < ind x`. -/
private theorem continuationChainSum_congr_right
    {s'₁ s'₂ : ∀ x y, normalizedCubicalChainAlgebra (M x y) R} {x y : P}
    (hs : ∀ z, ind z < ind x → s'₁ z y = s'₂ z y) :
    continuationChainSum ind ind ι ι R S.chain s'₁ h x y =
      continuationChainSum ind ind ι ι R S.chain s'₂ h x y := by
  rw [continuationChainSum_def, continuationChainSum_def]
  refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
  rcases lt_or_ge (ind z) (ind x) with hz | hz
  · rw [hs z hz]
  · simp [eq_zero_of_le hh hh₀ hz]

include hh hh₀ in
/-- The recursion defining the transport, as the homotopy equation solved for the target. -/
private theorem transportChain_eq (x y : P) :
    transportChain S h x y = S.chain x y - cubicalChainDifferential (M x y) R (h x y) +
      continuationChainSum ind ind ι ι R S.chain (transportChain S h) h x y := by
  rw [transportChain_eq_dite, continuationChainSum_def, ← add_assoc]
  refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
  split_ifs with hz
  · rfl
  · simp [eq_zero_of_le hh hh₀ (not_lt.1 hz)]

include hh in
/-- The chains of the transport are homogeneous of the degrees of a twisting chain system. -/
private theorem transportChain_mem :
    ∀ x y, transportChain S h x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1) := fun x ↦
  (wellFounded_ind_lt ind).induction (C := fun x ↦
      ∀ y, transportChain S h x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1))
    x fun x ih y ↦ by
    rw [transportChain_eq_dite]
    refine add_mem (add_mem (sub_mem (S.mem_graded x y) (cubicalChainDifferential_mem _ _ (hh x y)))
      (Submodule.sum_mem _ fun z _ ↦ ?_)) (Submodule.sum_mem _ fun z _ ↦ ?_)
    · have hdeg : ind z - ind x + 1 + (ind y - ind z) = ind y - ind x + 1 := by ring
      exact hdeg ▸ cubicalChainSumPairing_mem _ (S.mem_graded x z) (hh z y)
    · split_ifs with hz
      · have hdeg : ind z - ind x + (ind y - ind z + 1) = ind y - ind x + 1 := by ring
        rw [Units.smul_def]
        exact zsmul_mem (hdeg ▸ cubicalChainSumPairing_mem _ (hh x z) (ih z hz y)) _
      · rw [map_zero, smul_zero]
        exact zero_mem _

include hh hh₀ in
/-- The continuation sum of `S`, a family `s'` and `h` at `(a, b)`, with the second sum restricted
to the generators of index less than `t ≥ ind a`, is the continuation sum over all generators. -/
private theorem continuationChainSum_subtype (s' : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    {t : ℤ} {a : P} (ha : ind a ≤ t) (b : {z // ind z < t}) :
    continuationChainSum ind (fun z : {z // ind z < t} ↦ ind z.val) (fun x z y ↦ ι x z y.val)
        (fun x z y ↦ ι x z.val y.val) R S.chain (fun z w ↦ s' z.val w.val) (fun x z ↦ h x z.val)
        a b =
      continuationChainSum ind ind ι ι R S.chain s' h a b.val := by
  rw [continuationChainSum_def, continuationChainSum_def]
  refine congrArg _ (sum_subtype_ind_lt t (fun z ↦ (ind a - ind z - 1).negOnePow •
    cubicalChainSumPairing R (ι a z b.val) (h a z) (s' z b.val)) fun z hz ↦ ?_)
  simp [eq_zero_of_le hh hh₀ (ha.trans hz)]

include hh hh₀ in
/-- **The transport satisfies the twisting equation**, by induction on the index of the source. On
the generators of index less than `ind x` the transport is a twisting chain system, so the boundary
of the continuation sum of `(x, y)` is given by
`TauCeti.cubicalChainDifferential_continuationChainSum_of_eq_add`, with the error terms `s - s'`. -/
private theorem cubicalChainDifferential_transportChain
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c))) :
    ∀ x y, cubicalChainDifferential (M x y) R (transportChain S h x y) =
      twistingChainSum ind ι R (transportChain S h) x y := fun x ↦
  (wellFounded_ind_lt ind).induction (C := fun x ↦ ∀ y,
      cubicalChainDifferential (M x y) R (transportChain S h x y) =
        twistingChainSum ind ι R (transportChain S h) x y)
    x fun x ih y ↦ by
    have hmem := transportChain_mem S hh
    rcases le_or_gt (ind x) (ind y) with hxy | hyx
    · rw [eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hmem x y), map_zero,
        twistingChainSum_eq_zero_of_le hmem hxy]
    -- The boundary of the continuation sum, computed with the transport restricted to the
    -- generators of index less than `ind x`, a twisting chain system by induction.
    have key := cubicalChainDifferential_continuationChainSum_of_eq_add
      (κ := fun x z y ↦ ι x z y.val) (κ' := fun x z y ↦ ι x z.val y.val) S
      (restrictLt (transportChain S h) hmem (ind x) ih)
      (ν := fun z w ↦ h z w.val) (e := fun z w ↦ S.chain z w.val - transportChain S h z w.val)
      (fun z w ↦ hh z w.val) (fun z w ↦ sub_mem (S.mem_graded z w.val) (hmem z w.val))
      (x := x) (y := ⟨y, hyx⟩) (fun w z a b c ↦ hι x w z y a b c)
      (fun w z a b c ↦ hι x w z.val y a b c) (fun w z a b c ↦ hι x w.val z.val y a b c)
      (fun z _ hz ↦ by
        dsimp only [restrictLt]
        rw [continuationChainSum_subtype S hh hh₀ _ hz.le, transportChain_eq S hh hh₀ z y]
        abel)
      (fun z _ _ ↦ by
        dsimp only [restrictLt]
        rw [continuationChainSum_subtype S hh hh₀ _ le_rfl, transportChain_eq S hh hh₀ x z.val]
        abel)
    dsimp only [restrictLt] at key
    rw [continuationChainSum_subtype S hh hh₀ _ le_rfl] at key
    rw [sum_subtype_ind_lt (ind x) (fun z ↦ (ind x - ind z - 1).negOnePow •
      cubicalChainSumPairing R (ι x z y) (S.chain x z - transportChain S h x z)
        (transportChain S h z y)) fun z hz ↦ by
      rw [S.chain_eq_zero_of_le hz, eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega)
        (hmem x z), sub_zero, map_zero, LinearMap.zero_apply, smul_zero]] at key
    -- The boundary of the continuation sum is the difference of the two twisting sums.
    have hσ (z : P) : (ind z - ind x + 1).negOnePow = -(ind x - ind z).negOnePow :=
      Int.negOnePow_eq_neg_of_odd_sub ⟨ind z - ind x, by ring⟩
    have hε (z : P) : (ind x - ind z - 1).negOnePow = -(ind x - ind z).negOnePow :=
      Int.negOnePow_eq_neg_of_odd_sub ⟨-1, by ring⟩
    rw [transportChain_eq S hh hh₀ x y, map_add, map_sub, S.twisting,
      cubicalChainDifferential_cubicalChainDifferential, sub_zero, key]
    simp only [twistingChainSum_def, map_sub, LinearMap.sub_apply, smul_sub,
      Finset.sum_sub_distrib, hσ, hε, Units.neg_smul, Finset.sum_neg_distrib]
    abel

variable (h)

/-- **The transport of a twisting chain system along a family of chains.** Let the composition
maps be associative and let `h x y` be chains of `M x y` of cohomological degree `ind y - ind x`,
vanishing when `ind x = ind y`. The transport of `S` along `h` is the twisting chain system `S'`
with chains
`s' x y = s x y - ∂ h x y + Σ_z ι_* (s x z × h z y)
  + Σ_z (-1) ^ (ind x - ind z - 1) • ι_* (h x z × s' z y)`,
defined by induction on `ind x` (`TauCeti.TwistingChainSystem.transport_chain`): the twisting
chain system to which `h` is a homotopy from `S`. -/
def transport (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c))) :
    TwistingChainSystem ind ι R where
  chain := transportChain S h
  mem_graded := transportChain_mem S hh
  twisting := cubicalChainDifferential_transportChain S hh hh₀ hι

variable (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
  ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))

/-- The chains of the transport: the homotopy equation, solved for the target. -/
theorem transport_chain (x y : P) :
    (S.transport h hh hh₀ hι).chain x y =
      S.chain x y - cubicalChainDifferential (M x y) R (h x y) +
        continuationChainSum ind ind ι ι R S.chain (S.transport h hh hh₀ hι).chain h x y :=
  transportChain_eq S hh hh₀ x y

/-- **The homotopy from a twisting chain system to its transport** along `h`, with chains `h`. -/
def homotopyTransport : S.Homotopy (S.transport h hh hh₀ hι) where
  chain := h
  mem_graded := hh
  homotopy x y := by
    rw [transport_chain]
    abel

@[simp]
theorem homotopyTransport_chain : (S.homotopyTransport h hh hh₀ hι).chain = h :=
  (rfl)

variable {S} in
/-- **A homotopy determines its target.** If the chains of a homotopy from `S` to `S'` vanish
between generators of equal index, then `S'` is the transport of `S` along these chains. -/
theorem Homotopy.eq_transport {S' : TwistingChainSystem ind ι R} (T : S.Homotopy S')
    (hT : ∀ x y, ind x = ind y → T.chain x y = 0) :
    S' = S.transport T.chain T.mem_graded hT hι := by
  refine TwistingChainSystem.ext fun x ↦ (wellFounded_ind_lt ind).induction
    (C := fun x ↦ ∀ y, S'.chain x y = (S.transport T.chain T.mem_graded hT hι).chain x y)
    x fun x ih y ↦ ?_
  have hS' : S'.chain x y = S.chain x y - cubicalChainDifferential (M x y) R (T.chain x y) +
      continuationChainSum ind ind ι ι R S.chain S'.chain T.chain x y := by
    rw [T.homotopy]
    abel
  rw [hS', transport_chain, continuationChainSum_congr_right S T.mem_graded hT
    fun z hz ↦ ih z hz y]

end TwistingChainSystem

end Transport

/-! ### Replacing one chain by a homologous chain -/

section Single

variable {P : Type*} [Fintype P] [DecidableEq P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R]

namespace TwistingChainSystem

variable (S : TwistingChainSystem ind ι R) {x₀ y₀ : P}
  (c : normalizedCubicalChainAlgebra (M x₀ y₀) R)
  (hc : c ∈ cubicalChainGrading (M x₀ y₀) R (ind y₀ - ind x₀)) (hxy₀ : ind y₀ < ind x₀)
  (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
    ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))

/-- The family of chains with value `c` at `(x₀, y₀)` and `0` elsewhere. -/
private abbrev single : ∀ x y, normalizedCubicalChainAlgebra (M x y) R :=
  Pi.single (M := fun x ↦ ∀ y, normalizedCubicalChainAlgebra (M x y) R) x₀ (Pi.single y₀ c)

omit [Fintype P] in
private theorem single_eq_zero {x y : P} (hxy : x ≠ x₀ ∨ y ≠ y₀) : single c x y = 0 := by
  rcases eq_or_ne x x₀ with rfl | hx
  · simp [hxy.resolve_left (not_not.2 rfl)]
  · simp [hx]

omit [Fintype P] in
include hc in
private theorem single_mem (x y : P) :
    single c x y ∈ cubicalChainGrading (M x y) R (ind y - ind x) := by
  by_cases hxy : x = x₀ ∧ y = y₀
  · obtain ⟨rfl, rfl⟩ := hxy
    simpa using hc
  · rw [single_eq_zero c (not_and_or.1 hxy)]
    exact zero_mem _

omit [Fintype P] in
include hxy₀ in
private theorem single_eq_zero_of_ind_eq (x y : P) (hxy : ind x = ind y) : single c x y = 0 :=
  single_eq_zero c (not_and_or.1 fun ⟨hx, hy⟩ ↦ by rw [hx, hy] at hxy; omega)

/-- **Replacing one chain by a homologous chain**: the transport of `S` along the family of chains
with value `c` at `(x₀, y₀)` and `0` elsewhere, for a chain `c` of `M x₀ y₀` of cohomological
degree `ind y₀ - ind x₀ < 0`. Its chain at `(x₀, y₀)` is `s x₀ y₀ - ∂ c`
(`TauCeti.TwistingChainSystem.transportSingle_chain_self`), and its chains at the pairs through
which no broken trajectory passes `(x₀, y₀)` are those of `S`
(`TauCeti.TwistingChainSystem.transportSingle_chain_of_lt`). -/
def transportSingle : TwistingChainSystem ind ι R :=
  S.transport (single c) (single_mem c hc) (single_eq_zero_of_ind_eq c hxy₀) hι

/-- The homotopy from `S` to the replacement of the chain of `(x₀, y₀)`, supported at
`(x₀, y₀)` with value `c`. -/
def homotopyTransportSingle : S.Homotopy (S.transportSingle c hc hxy₀ hι) :=
  S.homotopyTransport _ _ _ hι

@[simp]
theorem homotopyTransportSingle_chain :
    (S.homotopyTransportSingle c hc hxy₀ hι).chain =
      Pi.single (M := fun x ↦ ∀ y, normalizedCubicalChainAlgebra (M x y) R) x₀ (Pi.single y₀ c) :=
  (rfl)

/-- The chain of the replacement at `(x₀, y₀)` is `s x₀ y₀ - ∂ c`. -/
theorem transportSingle_chain_self :
    (S.transportSingle c hc hxy₀ hι).chain x₀ y₀ =
      S.chain x₀ y₀ - cubicalChainDifferential (M x₀ y₀) R c := by
  -- In both sums of the continuation sum the family vanishes away from `(x₀, y₀)`, and at
  -- `(x₀, y₀)` the other factor is the chain of a pair of equal indices, which vanishes.
  have h₁ (z : P) : cubicalChainSumPairing R (ι x₀ z y₀) (S.chain x₀ z) (single c z y₀) = 0 := by
    rcases eq_or_ne z x₀ with rfl | hz
    · rw [S.chain_eq_zero_of_le le_rfl, map_zero, LinearMap.zero_apply]
    · rw [single_eq_zero c (Or.inl hz), map_zero]
  have h₂ (z : P) : (ind x₀ - ind z - 1).negOnePow • cubicalChainSumPairing R (ι x₀ z y₀)
      (single c x₀ z) ((S.transport (single c) (single_mem c hc)
        (single_eq_zero_of_ind_eq c hxy₀) hι).chain z y₀) = 0 := by
    rcases eq_or_ne z y₀ with rfl | hz
    · rw [chain_eq_zero_of_le _ le_rfl, map_zero, smul_zero]
    · rw [single_eq_zero c (Or.inr hz), map_zero, LinearMap.zero_apply, smul_zero]
  rw [transportSingle, transport_chain, continuationChainSum_def, Finset.sum_eq_zero fun z _ ↦ h₁ z,
    Finset.sum_eq_zero fun z _ ↦ h₂ z]
  simp

/-- The chains of the replacement at the pairs `(x, y)` with `ind x < ind x₀` or `ind y₀ < ind y`
are those of `S`. -/
theorem transportSingle_chain_of_lt {x y : P} (hxy : ind x < ind x₀ ∨ ind y₀ < ind y) :
    (S.transportSingle c hc hxy₀ hι).chain x y = S.chain x y := by
  -- Every term of the transport formula involves the family at a pair `(z, y)` with
  -- `ind x₀ ≤ ind x` or at a pair `(x, z)` with `ind y ≤ ind y₀`.
  have h₀ : single c x y = 0 := single_eq_zero c (hxy.imp (fun h hx ↦ by rw [hx] at h; omega)
    fun h hy ↦ by rw [hy] at h; omega)
  have h₁ (z : P) : cubicalChainSumPairing R (ι x z y) (S.chain x z) (single c z y) = 0 := by
    by_cases hz : z = x₀ ∧ y = y₀
    · obtain ⟨rfl, rfl⟩ := hz
      rw [S.chain_eq_zero_of_le (hxy.resolve_right (lt_irrefl _)).le, map_zero,
        LinearMap.zero_apply]
    · rw [single_eq_zero c (not_and_or.1 hz), map_zero]
  have h₂ (z : P) : (ind x - ind z - 1).negOnePow • cubicalChainSumPairing R (ι x z y)
      (single c x z) ((S.transport (single c) (single_mem c hc)
        (single_eq_zero_of_ind_eq c hxy₀) hι).chain z y) = 0 := by
    by_cases hz : x = x₀ ∧ z = y₀
    · obtain ⟨rfl, rfl⟩ := hz
      rw [chain_eq_zero_of_le _ (hxy.resolve_left (lt_irrefl _)).le, map_zero, smul_zero]
    · rw [single_eq_zero c (not_and_or.1 hz), map_zero, LinearMap.zero_apply, smul_zero]
  rw [transportSingle, transport_chain, continuationChainSum_def, Finset.sum_eq_zero fun z _ ↦ h₁ z,
    Finset.sum_eq_zero fun z _ ↦ h₂ z, h₀]
  simp

end TwistingChainSystem

end Single

/-! ### Representing chain systems -/

section Representing

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → TopCat.{u}}
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {k : Type u} [CommRing k] {A : ∀ x y, Set (M x y)}
  {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
    (ind x - ind y - 1).toNat}

namespace TwistingChainSystem

/-- **The transport of a representing chain system represents the same classes**, when the
composition maps take values in the subspaces `A x y`: each chain changes by a boundary and by a
chain of `A x y`. -/
theorem IsRepresenting.transport {S : TwistingChainSystem ind ι k} (hS : S.IsRepresenting A μ)
    (hA : ∀ x z y p, ι x z y p ∈ A x y) (h : ∀ x y, normalizedCubicalChainAlgebra (M x y) k)
    (hh : ∀ x y, h x y ∈ cubicalChainGrading (M x y) k (ind y - ind x))
    (hh₀ : ∀ x y, ind x = ind y → h x y = 0)
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c))) :
    (S.transport h hh hh₀ hι).IsRepresenting A μ := by
  refine (isRepresenting_iff _ μ).2 fun x y hxy ↦ ?_
  obtain ⟨b, hb, hbsum⟩ := exists_continuationChainSum_eq_cubicalChainSumMap
    (S := S) (S' := S.transport h hh hh₀ hι) hA hh x y
  have hdeg : ind y - ind x + 1 = -(((ind x - ind y - 1).toNat : ℕ) : ℤ) := by omega
  have hdeg' : ind y - ind x = -(((ind x - ind y - 1).toNat + 1 : ℕ) : ℤ) := by omega
  rw [transport_chain, ← hbsum]
  exact ((S.isRepresenting_iff μ).1 hS x y hxy).sub_cubicalChainDifferential_add
    (hdeg' ▸ hh x y) (hdeg ▸ hb)

/-- **Replacing one chain of a representing chain system by a homologous chain** gives a
representing chain system, when the composition maps take values in the subspaces `A x y`. -/
theorem IsRepresenting.transportSingle [DecidableEq P] {S : TwistingChainSystem ind ι k}
    (hS : S.IsRepresenting A μ) (hA : ∀ x z y p, ι x z y p ∈ A x y) {x₀ y₀ : P}
    (c : normalizedCubicalChainAlgebra (M x₀ y₀) k)
    (hc : c ∈ cubicalChainGrading (M x₀ y₀) k (ind y₀ - ind x₀)) (hxy₀ : ind y₀ < ind x₀)
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c))) :
    (S.transportSingle c hc hxy₀ hι).IsRepresenting A μ :=
  hS.transport hA _ _ _ hι

end TwistingChainSystem

end Representing

end TauCeti
