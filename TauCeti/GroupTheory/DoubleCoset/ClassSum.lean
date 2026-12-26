/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.DoubleCoset.Mass
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Group
import TauCeti.Algebra.Module.Rat
import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Weighted class sums and class integrals

Let `G` be a group with subgroups `Γ` and `K`. For `f : G → W` with values in a `ℚ`-vector space,
left invariant under `Γ` and right invariant under `K`, the **class sum** is

`S_{Γ,K}(f) = ∑_{Γ g K} f(g) / #Γ_g`,  `Γ_g = Γ ∩ g K g⁻¹`,

the sum over the double cosets `Γ \ G / K` (`TauCeti.doubleCosetClassSum`). A class with infinite
stabiliser has weight `0`. Through the bijection of `Γ \ G / K` with the orbits of `K` on `G ⧸ Γ`,
it is the weighted orbit sum `TauCeti.orbitSum` of the induced function on the orbit space
(`TauCeti.doubleCosetClassSum_eq_orbitSum`), and `S_{Γ,K}(1)` is the mass
`TauCeti.orbitMass K (G ⧸ Γ)`.

**Change of level** (`TauCeti.doubleCosetClassSum_comp_mul_right`): if `a⁻¹ K' a ⊂ K` has finite
index, then `S_{Γ,K'}(g ↦ f(g a)) = [K : a⁻¹ K' a] · S_{Γ,K}(f)`. Above the class of `g a` the
classes of `K'` are the orbits of `Γ_g` on `K / a⁻¹ K' a`, and the orbit-stabiliser count gives the
index; this is the index formula `TauCeti.orbitSum_comp_map_of_le` transported along conjugation by
`a`.

**Positivity** (`TauCeti.doubleCosetClassSum_pos`, `TauCeti.classIntegral_pos`): with finitely
many classes, a nonnegative function positive at a point with finite stabiliser has positive class
sum and class integral.

**Additive maps** (`TauCeti.map_doubleCosetClassSum`,
`TauCeti.map_doubleCosetClassSum_of_injective`): an additive map of the values commutes with class
sums over finitely many classes, and an injective one with all class sums, since it preserves the
support of the summand.

**Integrality** (`AddSubmonoid.nsmul_doubleCosetClassSum_mem`): the stabiliser orders `#Γ_g` are
the only denominators, so if `A` is a common multiple of all of them, then `A • S_{Γ,K}(f)` is a
sum of natural multiples of values of `f` and lies in every additive submonoid containing those
values. Classes with infinite stabiliser have weight `0`, so no finiteness assumption is needed.

**Unfolding along an orbit** (`TauCeti.doubleCosetClassSum_ncard_orbit_inter`): if `G` acts on a
type `X` and `ι : H →* G` embeds `H` onto `MulAction.stabilizer G e`, then the class sum for
`(Γ, K)` of the intersection count `#(Γ • e ∩ g K • e)` equals the mass
`orbitMass (K.comap ι) (H ⧸ Γ.comap ι)` of the preimage subgroups in `H` (with
`TauCeti.doubleCosetClassSum_ncard_orbit_inter_stabilizer` for `H = stabilizer G e`), requiring
only finiteness of the double cosets in `H` and of the Mackey subgroups at `ι h`.

**Counting transporters** (`TauCeti.finsum_inv_natCard_mackeySubgroup_mul_natCard_eq_relIndex`): if
`L ≤ K` and `Γ_x` is finite, then the numbers of `γ ∈ Γ` with `x⁻¹ γ y ∈ K`, summed over
representatives `y` of `Γ \ G / L` with weights `1 / #(Γ ∩ y L y⁻¹)`, give `[K : L]`.
`TauCeti.sum_inv_natCard_mackeySubgroup_mul_ncard_eq_relIndex` is the version for an injective
homomorphism into `G`.

For a topological group, the pair `(Γ, K)` has **finite type**
(`TauCeti.HasFiniteType Γ K`) if `K` is compact and open, `Γ \ G / K` is finite and every `Γ_g`
is finite. For `f` left `Γ`-invariant and fixed on the right by an open subgroup, the **class
integral** `I_{Γ,K}(f) = [K : J]⁻¹ S_{Γ,J}(f)` (`TauCeti.classIntegral`), computed at any open
`J ⊂ K` fixing `f` (`TauCeti.classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum`), is the
integral of `f` over `Γ \ G` for the Haar measure with `vol K = 1`. It is additive, commutes with
additive maps of the values, and is invariant under right translation
(`TauCeti.classIntegral_comp_mul_right`).

## Main definitions

* `TauCeti.doubleCosetClassSum Γ K f`: the weighted class sum `∑_{Γ g K} f(g) / #(Γ ∩ g K g⁻¹)`.
* `TauCeti.HasFiniteType Γ K`: `(Γ, K)` has finite type.
* `TauCeti.classIntegral Γ K f`: the class integral `[K : J]⁻¹ S_{Γ,J}(f)`,
  `J = K ∩ rightTranslationStabilizer f`, where `TauCeti.rightTranslationStabilizer f` (from
  `TauCeti.Topology.Algebra.Group.LocallyConstant`) is the subgroup of `k` with `f (g * k) = f g`
  for all `g`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.
* M. Greenberg and J. Voight, *Lattice methods for algebraic modular forms on classical groups*,
  in *Computations with modular forms*, Springer, 2014.

The definitions and the statements of change of level and of the properties of the class integral
are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean` (`New.classSum`, `New.classAut`,
`New.classSum_eq_finsum_of_rep`) and `src/Lib/Adelic/Hecke/ClassSums.lean` (`New.HasFiniteType`,
`New.classIntegral`, `New.classSum_eq_relIndex_smul`,
`New.classIntegral_eq_classSum_mul`, `New.classIntegral_sum`, `New.classIntegral_add`,
`New.classIntegral_map_mul_right`, `New.classSum_pos`, `New.classSum_ite_card_classAut`,
`New.classSum_card_orbit`);
the proofs here go through the weighted orbit sums of `TauCeti/GroupTheory/DoubleCoset/Mass.lean`,
and `TauCeti.doubleCosetClassSum_ncard_orbit_inter` is generalized here to purely algebraic `ℚ`
class sums without topology or finiteness of `Γ \ G / K`.
`AddSubmonoid.nsmul_doubleCosetClassSum_mem` is `New.smul_classSum_mem` in
`src/Lib/Adelic/Hecke/ClassSums.lean` of leanprover-community/riemann-hypothesis at bc0e48a9c6
(Apache 2.0; it descends from https://github.com/lsernau/grh-lean), used there for
`New.Rows.weylGauge_classSum_le_one` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`.
The counts of transporters are adapted from
`New.Space.sum_inv_card_classAut_mul_card_eq_relIndex` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of the same repository and commit.
-/

public section

open MulAction Pointwise

namespace TauCeti

variable {G W W' : Type*} [Group G] [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']

/-! ### Class sums -/

section ClassSum

variable (Γ K : Subgroup G)

/-- **The weighted class sum** `S_{Γ,K}(f) = ∑_{Γ g K} f(g) / #(Γ ∩ g K g⁻¹)` over the double
cosets `Γ \ G / K`, evaluated at the chosen representatives. A class with infinite stabiliser has
weight `0`, and the sum is `0` when its summand has infinite support. For `f` left invariant under
`Γ` and right invariant under `K` any representatives serve
(`TauCeti.doubleCosetClassSum_eq_finsum`). -/
noncomputable def doubleCosetClassSum (f : G → W) : W :=
  ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) K,
    (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹ • f q.out

theorem doubleCosetClassSum_def (f : G → W) :
    doubleCosetClassSum Γ K f = ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) K,
      (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹ • f q.out :=
  (rfl)

variable {Γ K}

/-- **Weighted sums over representatives are weighted orbit sums.** If `F` is a function on the
orbits of `K` on `G ⧸ Γ` with `F (K g⁻¹ Γ) = f g` for every `g`, and `c q` represents the double
coset `q`, then `∑_q f(c q) / #Γ_{c q} = ∑_x c(x)⁻¹ F(x)`. -/
theorem finsum_inv_natCard_mackeySubgroup_smul_eq_orbitSum {f : G → W}
    (F : orbitRel.Quotient K (G ⧸ Γ) → W)
    (hF : ∀ g : G, F (Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ)) = f g)
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q) :
    ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : ℚ)⁻¹ • f (c q) = orbitSum K (G ⧸ Γ) F := by
  rw [orbitSum_def, ← finsum_comp_equiv (doubleCosetQuotientEquivOrbitRelQuotient Γ K)]
  refine finsum_congr fun q ↦ ?_
  conv_rhs => rw [← hc q]
  rw [cardStabilizerOnOrbit_doubleCosetQuotientEquivOrbitRelQuotient_mk,
    natCard_mackeySubgroup_inv_subgroupOf, doubleCosetQuotientEquivOrbitRelQuotient_mk, hF]

/-- **The class sum as a weighted orbit sum.** If `F` is a function on the orbits of `K` on
`G ⧸ Γ` with `F (K g⁻¹ Γ) = f g` for every `g`, then `S_{Γ,K}(f) = ∑_x c(x)⁻¹ F(x)`. -/
theorem doubleCosetClassSum_eq_orbitSum {f : G → W} (F : orbitRel.Quotient K (G ⧸ Γ) → W)
    (hF : ∀ g : G, F (Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ)) = f g) :
    doubleCosetClassSum Γ K f = orbitSum K (G ⧸ Γ) F :=
  finsum_inv_natCard_mackeySubgroup_smul_eq_orbitSum F hF (fun q ↦ q.out) DoubleCoset.out_eq'

/-- A function that is left invariant under `Γ` and right invariant under `K` induces a function
on the orbits of `K` on `G ⧸ Γ`, with value `f g` at the orbit of `g⁻¹ Γ`. -/
theorem exists_orbitRelQuotient_apply_eq {X : Type*} {f : G → X}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    ∃ F : orbitRel.Quotient K (G ⧸ Γ) → X,
      ∀ g : G, F (Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ)) = f g := by
  refine ⟨fun p ↦ f ((doubleCosetQuotientEquivOrbitRelQuotient Γ K).symm p).out, fun g ↦ ?_⟩
  dsimp only
  rw [doubleCosetQuotientEquivOrbitRelQuotient_symm_mk, inv_inv]
  obtain ⟨γ, hγ, k, hk, h⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  rw [h, hr k hk, hl γ hγ]

/-- **Any representatives serve.** For `f` left invariant under `Γ` and right invariant under `K`,
and any representatives `c q` of the double cosets, `S_{Γ,K}(f) = ∑_q f(c q) / #Γ_{c q}`. -/
theorem doubleCosetClassSum_eq_finsum {f : G → W} (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g) (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q) :
    doubleCosetClassSum Γ K f =
      ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : ℚ)⁻¹ • f (c q) := by
  obtain ⟨F, hF⟩ := exists_orbitRelQuotient_apply_eq hl hr
  rw [doubleCosetClassSum_eq_orbitSum F hF,
    finsum_inv_natCard_mackeySubgroup_smul_eq_orbitSum F hF c hc]

/-- The class sum of the constant `1` is the mass of the class set. -/
theorem doubleCosetClassSum_one :
    doubleCosetClassSum Γ K (fun _ ↦ (1 : ℚ)) = orbitMass K (G ⧸ Γ) := by
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq', doubleCosetClassSum_def]
  simp

/-- **Change of level and of variable.** Let `f` be left invariant under `Γ` and right invariant
under `K`, and let `a⁻¹ K' a ⊂ K` have finite index. Then
`S_{Γ,K'}(g ↦ f (g a)) = [K : a⁻¹ K' a] · S_{Γ,K}(f)`. -/
theorem doubleCosetClassSum_comp_mul_right {K' : Subgroup G} {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g) (a : G)
    (hle : MulAut.conj a⁻¹ • K' ≤ K) [(MulAut.conj a⁻¹ • K').IsFiniteRelIndex K] :
    doubleCosetClassSum Γ K' (fun g ↦ f (g * a)) =
      (MulAut.conj a⁻¹ • K').relIndex K • doubleCosetClassSum Γ K f := by
  -- Pull the induced function on `K \ (G ⧸ Γ)` back to `L = a⁻¹ K' a`, where the index formula
  -- applies, and transport it to `K'` along conjugation by `a` and left translation by `a⁻¹`.
  set L := MulAut.conj a⁻¹ • K'
  obtain ⟨F, hF⟩ := exists_orbitRelQuotient_apply_eq hl hr
  let π := Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := G ⧸ Γ) hle)
  let e : G ⧸ Γ ≃ G ⧸ Γ := MulAction.toPerm a⁻¹
  have he (k : K') (x : G ⧸ Γ) : e (k • x) = Subgroup.equivSMul (MulAut.conj a⁻¹) K' k • e x := by
    simp [e, Subgroup.smul_def, mul_smul]
  have h_transport := orbitSum_congr (Subgroup.equivSMul (MulAut.conj a⁻¹) K') e he (F ∘ π)
  rw [orbitSum_comp_map_of_le hle F] at h_transport
  rw [doubleCosetClassSum_eq_orbitSum F hF, ← h_transport]
  refine doubleCosetClassSum_eq_orbitSum _ fun g ↦ ?_
  rw [Function.comp_apply, MulAction.orbitRelQuotientCongr_mk, Function.comp_apply, ← hF (g * a)]
  simp [e, π, mul_inv_rev]

/-- **Change of level.** For `f` left invariant under `Γ` and right invariant under `K`, and
`J ⊂ K` of finite index, `S_{Γ,J}(f) = [K : J] · S_{Γ,K}(f)`. -/
theorem doubleCosetClassSum_eq_relIndex_smul_of_le {J : Subgroup G} {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g) (hJK : J ≤ K)
    [J.IsFiniteRelIndex K] :
    doubleCosetClassSum Γ J f = J.relIndex K • doubleCosetClassSum Γ K f := by
  have hJ : MulAut.conj (1 : G)⁻¹ • J = J := by simp
  have : (MulAut.conj (1 : G)⁻¹ • J).IsFiniteRelIndex K := by rw [hJ]; infer_instance
  simpa [hJ] using doubleCosetClassSum_comp_mul_right hl hr 1 (by rw [hJ]; exact hJK)

/-- Scalar multiplication commutes with the weighted class sum, even for an infinite class set. -/
@[simp]
theorem doubleCosetClassSum_smul {R : Type*} [Semiring R] [IsDomain R] [Module R W]
    [Module.IsTorsionFree R W] (c : R) (f : G → W) :
    doubleCosetClassSum Γ K (c • f) = c • doubleCosetClassSum Γ K f := by
  simp only [doubleCosetClassSum_def, Pi.smul_apply, smul_finsum]
  exact finsum_congr fun _ ↦ smul_comm _ _ _

/-- Class sums over finitely many classes are additive. -/
theorem doubleCosetClassSum_add [Finite (DoubleCoset.Quotient (Γ : Set G) K)] (f f' : G → W) :
    doubleCosetClassSum Γ K (f + f') = doubleCosetClassSum Γ K f + doubleCosetClassSum Γ K f' := by
  simp only [doubleCosetClassSum_def, Pi.add_apply, smul_add]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

/-- Class sums over finitely many classes commute with finite sums. -/
theorem doubleCosetClassSum_finsetSum [Finite (DoubleCoset.Quotient (Γ : Set G) K)] {α : Type*}
    (s : Finset α) (f : α → G → W) :
    doubleCosetClassSum Γ K (∑ a ∈ s, f a) = ∑ a ∈ s, doubleCosetClassSum Γ K (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [doubleCosetClassSum_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, doubleCosetClassSum_add, ih, Finset.sum_insert ha]

/-- Additive maps of the values commute with class sums over finitely many classes. -/
theorem map_doubleCosetClassSum [Finite (DoubleCoset.Quotient (Γ : Set G) K)] (φ : W →+ W')
    (f : G → W) : φ (doubleCosetClassSum Γ K f) = doubleCosetClassSum Γ K (φ ∘ f) := by
  simp only [doubleCosetClassSum_def, φ.map_finsum (Set.toFinite _), map_rat_smul,
    Function.comp_apply]

/-- Injective additive maps of the values commute with class sums, with no finiteness hypothesis on
the classes: `φ` sends the summand to a function with the same support (Mathlib's
`AddMonoidHom.map_finsum_of_injective`). -/
theorem map_doubleCosetClassSum_of_injective (φ : W →+ W') (hφ : Function.Injective φ)
    (f : G → W) : φ (doubleCosetClassSum Γ K f) = doubleCosetClassSum Γ K (φ ∘ f) := by
  simp only [doubleCosetClassSum_def, Function.comp_apply, ← map_rat_smul φ]
  exact φ.map_finsum_of_injective hφ _

/-- **Integrality of class sums.** If `A` is a common multiple of the orders of all stabilisers
`Γ ∩ g K g⁻¹` and every value of `f` lies in an additive submonoid `S`, then `A` times the class
sum of `f` lies in `S`. -/
theorem _root_.AddSubmonoid.nsmul_doubleCosetClassSum_mem (S : AddSubmonoid W) {f : G → W} {A : ℕ}
    (hA : ∀ g, Nat.card (mackeySubgroup g K Γ) ∣ A) (hf : ∀ g, f g ∈ S) :
    A • doubleCosetClassSum Γ K f ∈ S := by
  rw [doubleCosetClassSum_def]
  -- `x ↦ A • x` is additive, so it suffices that `A` times each weighted term lies in `S`.
  refine finsum_induction (fun x ↦ A • x ∈ S) (by simp)
    (fun x y hx hy ↦ by simpa [smul_add] using S.add_mem hx hy) fun q ↦ ?_
  obtain ⟨m, hm⟩ := hA q.out
  rcases eq_or_ne (Nat.card (mackeySubgroup q.out K Γ)) 0 with h0 | h0
  · rw [h0, Nat.cast_zero, inv_zero, zero_smul, smul_zero]
    exact S.zero_mem
  · -- `A / #Γ_g = m` is a natural number.
    have hq : ((A : ℚ) * (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹) = m := by
      rw [hm, Nat.cast_mul, mul_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h0)]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hq, Nat.cast_smul_eq_nsmul]
    exact S.nsmul_mem (hf _) m

/-- **The class sum is positive** on a nonnegative function with values in an ordered `ℚ`-module,
left invariant under `Γ` and right invariant under `K`, that is positive somewhere, when there are
finitely many classes and the stabiliser `Γ ∩ g₀ K g₀⁻¹` at a point `g₀` where it is positive is
finite. -/
theorem doubleCosetClassSum_pos [PartialOrder W] [IsOrderedAddMonoid W] [PosSMulStrictMono ℚ W]
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    {f : G → W} (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hr : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (h_nonneg : ∀ g, 0 ≤ f g) {g₀ : G} (h_pos : 0 < f g₀)
    (hfin : Finite (mackeySubgroup g₀ K Γ)) : 0 < doubleCosetClassSum Γ K f := by
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  -- The stabiliser at the representative of the class of `g₀` is isomorphic to that at `g₀`.
  obtain ⟨e⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq (s := g₀)
    (DoubleCoset.out_eq' (DoubleCoset.mk Γ K g₀)).symm
  have := Finite.of_equiv _ e.toEquiv
  rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos'
    (fun q _ ↦ smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (h_nonneg _))
    ⟨DoubleCoset.mk Γ K g₀, Finset.mem_univ _,
      smul_pos (inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)) ?_⟩
  rwa [DoubleCoset.apply_out_mk hl hr]

end ClassSum

/-! ### Unfolding class sums along an orbit -/

section OrbitClassSum

open Classical in
private theorem exists_transporter_finset (Γ K : Subgroup G) (g h : G)
    [Finite (mackeySubgroup h K Γ)] :
    ∃ s : Finset G, (∀ γ : G, γ ∈ s ↔ γ ∈ Γ ∧ g⁻¹ * γ * h ∈ K) ∧
      s.card = if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K h then
        Nat.card (mackeySubgroup g K Γ) else 0 := by
  by_cases heq : DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K h
  · obtain ⟨e⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq heq
    have : Finite (mackeySubgroup g K Γ) := Finite.of_equiv _ e.symm.toEquiv
    have : Finite {γ : Γ // g⁻¹ * γ * h ∈ K} := finite_inv_mul_mul_mem (s := g) (H := K) (K := Γ) h
    let _ : Fintype {γ : Γ // g⁻¹ * γ * h ∈ K} := Fintype.ofFinite _
    refine ⟨(Finset.univ : Finset {γ : Γ // g⁻¹ * γ * h ∈ K}).map
        ⟨fun x ↦ x.val.val, Subtype.val_injective.comp Subtype.val_injective⟩, ?_, ?_⟩
    · intro γ
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Subtype.exists]
      exact ⟨by rintro ⟨γ', hγ', hK, rfl⟩; exact ⟨hγ', hK⟩, fun ⟨hγ, hK⟩ ↦ ⟨γ, hγ, hK, rfl⟩⟩
    · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
        natCard_inv_mul_mul_mem_eq_ite]
  · have hemp := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne (Ne.symm heq)
    refine ⟨∅, fun γ ↦ ?_, by simp [heq]⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun hγ hK ↦ hemp.false ⟨⟨γ, hγ⟩, hK⟩

/-- The class sum of the function equal to `#(Γ ∩ g K g⁻¹)` on the double coset `Γ g₀ K` and `0`
elsewhere is `1`, provided `Γ ∩ g₀ K g₀⁻¹` is finite. -/
theorem doubleCosetClassSum_ite_natCard_mackeySubgroup (Γ K : Subgroup G) (g₀ : G)
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) K)] [Finite (mackeySubgroup g₀ K Γ)] :
    doubleCosetClassSum Γ K (fun g : G ↦
      if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K g₀ then
        (Nat.card (mackeySubgroup g K Γ) : ℚ)
      else 0) = 1 := by
  rw [doubleCosetClassSum_def,
    finsum_eq_single _ (DoubleCoset.mk Γ K g₀) (fun q hq ↦ by
      simp [DoubleCoset.out_eq', hq])]
  set q₀ : DoubleCoset.Quotient (Γ : Set G) K := DoubleCoset.mk Γ K g₀
  have hfin : Finite (mackeySubgroup q₀.out K Γ) := by
    obtain ⟨e⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq (DoubleCoset.out_eq' q₀).symm
    exact Finite.of_equiv _ e.toEquiv
  simp only [DoubleCoset.out_eq', ↓reduceIte, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

open Classical in
private theorem card_filter_smul_eq {H X : Type*} [Group H] [MulAction G X]
    {Γ K : Subgroup G} {e : X} {ι : H →* G} (hι : Function.Injective ι)
    (he : MulAction.stabilizer G e = ι.range) {g a k : G} {h d : H} (ha : a ∈ Γ) (hk : k ∈ K)
    (hh : ι h = a⁻¹ * g * k) [Finite (mackeySubgroup d (K.comap ι) (Γ.comap ι))]
    {T : Finset G} (mem_T : ∀ γ : G, γ ∈ T ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d ∈ K) :
    (T.filter fun γ ↦ a • e = γ • e).card =
      if DoubleCoset.mk (Γ.comap ι) (K.comap ι) h = DoubleCoset.mk (Γ.comap ι) (K.comap ι) d then
        Nat.card (mackeySubgroup h (K.comap ι) (Γ.comap ι))
      else 0 := by
  obtain ⟨s, mem_s, card_s⟩ := exists_transporter_finset (Γ.comap ι) (K.comap ι) h d
  have mem_s_iff (δ : H) : δ ∈ s ↔ a * ι δ ∈ T := by
    have h_eq : ι (h⁻¹ * δ * d) = k⁻¹ * (g⁻¹ * (a * ι δ) * ι d) := by
      simp [map_mul, map_inv, hh, mul_assoc]
    rw [mem_s, mem_T, Subgroup.mem_comap, Subgroup.mem_comap, h_eq,
      K.mul_mem_cancel_left (K.inv_mem hk), Γ.mul_mem_cancel_left ha]
  have hfibre : T.filter (fun γ ↦ a • e = γ • e) =
      s.map ⟨fun δ ↦ a * ι δ, (mul_right_injective a).comp hι⟩ := by
    ext γ
    obtain ⟨x, rfl⟩ : ∃ x : G, a * x = γ := mul_left_surjective a γ
    have hsmul : a • e = (a * x) • e ↔ ∃ δ : H, ι δ = x := by
      rw [mul_smul, smul_left_cancel_iff, eq_comm, ← MulAction.mem_stabilizer_iff, he,
        MonoidHom.mem_range]
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, hsmul, mem_s_iff,
      mul_right_inj]
    constructor
    · rintro ⟨hmem, δ, rfl⟩; exact ⟨δ, hmem, rfl⟩
    · rintro ⟨δ, hmem, rfl⟩; exact ⟨hmem, δ, rfl⟩
  rw [hfibre, Finset.card_map, card_s]

private abbrev ComapQuot {H : Type*} [Group H] (Γ K : Subgroup G) (ι : H →* G) : Type _ :=
  DoubleCoset.Quotient ((Γ.comap ι : Subgroup H) : Set H) (K.comap ι)

private noncomputable def comapWeight {H : Type*} [Group H] (Γ K : Subgroup G) (ι : H →* G)
    (d : ComapQuot Γ K ι) : ℚ :=
  (Nat.card (mackeySubgroup d.out (K.comap ι) (Γ.comap ι)) : ℚ)⁻¹

open Classical in
private theorem sum_transporter_ite_eq {H X : Type*} [Group H] [MulAction G X]
    {Γ K : Subgroup G} {e : X} {ι : H →* G} (hι : Function.Injective ι)
    (he : MulAction.stabilizer G e = ι.range) [Fintype (ComapQuot Γ K ι)]
    (hΔ : ∀ h : H, Finite (mackeySubgroup h (K.comap ι) (Γ.comap ι)))
    {g : G} {T : ComapQuot Γ K ι → Finset G}
    (mem_T : ∀ d γ, γ ∈ T d ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d.out ∈ K) (y : X) :
    ∑ d : ComapQuot Γ K ι, ∑ γ ∈ T d, (if y = γ • e then comapWeight Γ K ι d else 0) =
      if y ∈ MulAction.orbit Γ e ∩ g • MulAction.orbit K e then 1 else 0 := by
  by_cases hy : y ∈ MulAction.orbit Γ e ∩ g • MulAction.orbit K e
  · simp only [hy, ↓reduceIte]
    obtain ⟨⟨⟨a, ha⟩, rfl⟩, hyK⟩ := hy
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hyK
    obtain ⟨⟨k, hk⟩, hka⟩ := hyK
    simp only [Subgroup.smul_def] at hka
    have hmem_stab : a⁻¹ * g * k ∈ MulAction.stabilizer G e := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hka, smul_inv_smul, inv_smul_smul]
    obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp (he ▸ hmem_stab)
    have hinner (d : ComapQuot Γ K ι) :
        (∑ γ ∈ T d, if a • e = γ • e then comapWeight Γ K ι d else 0) =
          if DoubleCoset.mk (Γ.comap ι) (K.comap ι) h = d then 1 else 0 := by
      have := hΔ d.out
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_smul_eq hι he ha hk hh (mem_T d), DoubleCoset.out_eq']
      split_ifs with hd
      · obtain ⟨e'⟩ :=
          nonempty_mulEquiv_mackeySubgroup_of_mk_eq (hd.trans (DoubleCoset.out_eq' d).symm)
        rw [comapWeight, Nat.card_congr e'.toEquiv,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
      · simp
    simp only [Subgroup.smul_def, hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun γ hγ ↦ ?_
    refine ite_eq_right_iff.mpr fun hyγ ↦ (hy ?_).elim
    obtain ⟨hγΓ, hγK⟩ := (mem_T d γ).mp hγ
    have hfix : ι d.out • e = e :=
      MulAction.mem_stabilizer_iff.mp (he.symm ▸ (MonoidHom.mem_range.mpr ⟨d.out, rfl⟩))
    refine ⟨⟨⟨γ, hγΓ⟩, hyγ.symm⟩, Set.mem_smul_set_iff_inv_smul_mem.mpr
      ⟨⟨g⁻¹ * γ * ι d.out, hγK⟩, ?_⟩⟩
    dsimp only
    rw [Subgroup.smul_def, mul_smul, mul_smul, hfix, hyγ]

open Classical in
private theorem ncard_orbit_inter_eq_sum {H X : Type*} [Group H] [MulAction G X]
    {Γ K : Subgroup G} {e : X} {ι : H →* G} (hι : Function.Injective ι)
    (he : MulAction.stabilizer G e = ι.range) [Fintype (ComapQuot Γ K ι)]
    (hΔ : ∀ h : H, Finite (mackeySubgroup h (K.comap ι) (Γ.comap ι)))
    {g : G} {T : ComapQuot Γ K ι → Finset G}
    (mem_T : ∀ d γ, γ ∈ T d ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d.out ∈ K) :
    ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ) =
      ∑ d : ComapQuot Γ K ι, ((T d).card : ℚ) * comapWeight Γ K ι d := by
  let F : Finset X := Finset.univ.biUnion fun d ↦ (T d).image (· • e)
  have hsub : MulAction.orbit Γ e ∩ g • MulAction.orbit K e ⊆ (F : Set X) := fun y hy ↦ by
    have h1 := sum_transporter_ite_eq hι he hΔ mem_T y
    simp only [hy, ↓reduceIte] at h1
    by_contra hyF
    exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun γ hγ ↦
      ite_eq_right_iff.mpr fun heq ↦ (hyF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_univ d, Finset.mem_image.mpr ⟨γ, hγ, heq.symm⟩⟩))).elim))
  calc ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ)
      = ∑ y ∈ F, if y ∈ MulAction.orbit Γ e ∩ g • MulAction.orbit K e then (1 : ℚ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Set.ncard_coe_finset]
        congr 2; ext y
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨fun hy ↦ ⟨hsub hy, hy⟩, fun h ↦ h.2⟩
    _ = ∑ y ∈ F, ∑ d, ∑ γ ∈ T d, if y = γ • e then comapWeight Γ K ι d else 0 :=
        Finset.sum_congr rfl fun y _ ↦ (sum_transporter_ite_eq hι he hΔ mem_T y).symm
    _ = ∑ d, ∑ γ ∈ T d, ∑ y ∈ F, if y = γ • e then comapWeight Γ K ι d else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
    _ = ∑ d, ((T d).card : ℚ) * comapWeight Γ K ι d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hmem (γ : G) (hγ : γ ∈ T d) : γ • e ∈ F :=
          Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_image.mpr ⟨γ, hγ, rfl⟩⟩
        calc ∑ γ ∈ T d, ∑ y ∈ F, (if y = γ • e then comapWeight Γ K ι d else 0)
            = ∑ _γ ∈ T d, comapWeight Γ K ι d :=
              Finset.sum_congr rfl fun γ hγ ↦ by
                simp only [Finset.sum_ite_eq', hmem γ hγ, ↓reduceIte]
          _ = ((T d).card : ℚ) * comapWeight Γ K ι d := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Unfolding a double-coset class sum along an orbit.** Let `G` act on `X`, let `ι : H →* G` be
an injective homomorphism onto `MulAction.stabilizer G e`, and let `Γ, K ≤ G`. If the preimage
subgroups `Γ.comap ι` and `K.comap ι` in `H` have finitely many double cosets and every Mackey
subgroup `Γ ∩ (ι h) K (ι h)⁻¹` is finite, then the class sum for `(Γ, K)` of the intersection
count `#(Γ • e ∩ g K • e)` equals the mass `orbitMass (K.comap ι) (H ⧸ Γ.comap ι)`. -/
theorem doubleCosetClassSum_ncard_orbit_inter {H X : Type*} [Group H] [MulAction G X]
    (Γ K : Subgroup G) (e : X) (ι : H →* G) (hι : Function.Injective ι)
    (he : MulAction.stabilizer G e = ι.range)
    [Finite (DoubleCoset.Quotient ((Γ.comap ι : Subgroup H) : Set H) (K.comap ι))]
    (hΓ : ∀ h : H, Finite (mackeySubgroup (ι h) K Γ)) :
    doubleCosetClassSum Γ K
        (fun g : G ↦ ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ)) =
      orbitMass (K.comap ι) (H ⧸ Γ.comap ι) := by
  classical
  let _ : Fintype (ComapQuot Γ K ι) := Fintype.ofFinite _
  have hΔ : ∀ h : H, Finite (mackeySubgroup h (K.comap ι) (Γ.comap ι)) := fun h ↦ by
    have := hΓ h; exact finite_mackeySubgroup_comap hι
  choose T mem_T card_T using fun (g : G) (d : ComapQuot Γ K ι) ↦
    have := hΓ d.out; exists_transporter_finset Γ K g (ι d.out)
  have hcard (g : G) :
      ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ) =
        ∑ d, ((T g d).card : ℚ) * comapWeight Γ K ι d := ncard_orbit_inter_eq_sum hι he hΔ (mem_T g)
  have hsupp (d : ComapQuot Γ K ι) :
      (Function.support fun q : DoubleCoset.Quotient (Γ : Set G) K ↦
        (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹ •
          (((T q.out d).card : ℚ) * comapWeight Γ K ι d)).Finite :=
    (Set.finite_singleton (DoubleCoset.mk Γ K (ι d.out))).subset fun q hq ↦ by
      by_contra hne
      have hne' : q ≠ DoubleCoset.mk Γ K (ι d.out) := by simpa using hne
      simp [card_T, DoubleCoset.out_eq', hne'] at hq
  calc doubleCosetClassSum Γ K
          (fun g : G ↦ ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ))
      = ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) K,
          ∑ d, (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹ •
            (((T q.out d).card : ℚ) * comapWeight Γ K ι d) := by
        simp only [doubleCosetClassSum_def, hcard, Finset.smul_sum]
    _ = ∑ d, (doubleCosetClassSum Γ K fun g ↦ ((T g d).card : ℚ)) * comapWeight Γ K ι d := by
        rw [finsum_sum_comm (f := fun (q : DoubleCoset.Quotient (Γ : Set G) K) d ↦
          (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹ •
            (((T q.out d).card : ℚ) * comapWeight Γ K ι d))
          Finset.univ (fun d _ ↦ hsupp d)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [doubleCosetClassSum_def, smul_eq_mul, ← mul_assoc, ← finsum_mul]
    _ = ∑ d, comapWeight Γ K ι d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have := hΓ d.out
        simp only [card_T, apply_ite (Nat.cast (R := ℚ)), Nat.cast_zero,
          doubleCosetClassSum_ite_natCard_mackeySubgroup, one_mul]
    _ = orbitMass (K.comap ι) (H ⧸ Γ.comap ι) := by
        rw [orbitMass_eq_finsum_doubleCoset (fun d ↦ d.out) DoubleCoset.out_eq',
          finsum_eq_sum_of_fintype]
        simp only [comapWeight]

/-- Specialization of `TauCeti.doubleCosetClassSum_ncard_orbit_inter` to `H = stabilizer G e`
with its subtype inclusion. -/
theorem doubleCosetClassSum_ncard_orbit_inter_stabilizer {X : Type*} [MulAction G X]
    (Γ K : Subgroup G) (e : X)
    [hfin : Finite (DoubleCoset.Quotient
      ((Γ.subgroupOf (MulAction.stabilizer G e) : Subgroup (MulAction.stabilizer G e)) :
        Set (MulAction.stabilizer G e))
      (K.subgroupOf (MulAction.stabilizer G e)))]
    (hΓ : ∀ h : MulAction.stabilizer G e, Finite (mackeySubgroup (h : G) K Γ)) :
    doubleCosetClassSum Γ K
        (fun g : G ↦ ((MulAction.orbit Γ e ∩ g • MulAction.orbit K e).ncard : ℚ)) =
      orbitMass (K.subgroupOf (MulAction.stabilizer G e))
        (MulAction.stabilizer G e ⧸ Γ.subgroupOf (MulAction.stabilizer G e)) := by
  simp only [← Subgroup.comap_subtype] at hfin ⊢
  exact doubleCosetClassSum_ncard_orbit_inter (H := MulAction.stabilizer G e) Γ K e
    (MulAction.stabilizer G e).subtype Subtype.val_injective (by simp) hΓ

end OrbitClassSum

/-! ### Weighted counts of transporters -/

section Transporter

/-- If `L ≤ K`, the stabilizer `Γ ∩ x K x⁻¹` is finite and `x K` meets finitely many double cosets
`Γ g L`, then `L` has finite index in `K`. -/
private theorem isFiniteRelIndex_of_finite_setOf_mk {Γ L K : Subgroup G} (hLK : L ≤ K) (x : G)
    [Finite (mackeySubgroup x K Γ)]
    (h : {q : DoubleCoset.Quotient (Γ : Set G) L |
      ∃ k ∈ K, DoubleCoset.mk Γ L (x * k) = q}.Finite) : L.IsFiniteRelIndex K := by
  have := h.to_subtype
  choose r hr hrq using fun q : {q : DoubleCoset.Quotient (Γ : Set G) L |
    ∃ k ∈ K, DoubleCoset.mk Γ L (x * k) = q} ↦ q.property
  -- The cosets in `K / L` over one double coset form an orbit of the stabilizer.
  have hsurj : Function.Surjective fun p : {q : DoubleCoset.Quotient (Γ : Set G) L |
      ∃ k ∈ K, DoubleCoset.mk Γ L (x * k) = q} × mackeySubgroup x K Γ ↦
      (QuotientGroup.mk ⟨x⁻¹ * p.2 * x * r p.1,
        mul_mem (mem_mackeySubgroup_iff.1 p.2.property).2 (hr p.1)⟩ : K ⧸ L.subgroupOf K) := by
    refine fun c ↦ QuotientGroup.induction_on c fun k ↦ ?_
    let q : {q : DoubleCoset.Quotient (Γ : Set G) L |
      ∃ k ∈ K, DoubleCoset.mk Γ L (x * k) = q} := ⟨_, k, k.property, rfl⟩
    obtain ⟨γ, hγ, l, hl, h_eq⟩ := DoubleCoset.eq.1 (hrq q)
    have hγx : x⁻¹ * γ * x = k * l⁻¹ * (r q)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← inv_mul_cancel_left x (k : G), h_eq]
      group
    refine ⟨(q, ⟨γ, mem_mackeySubgroup_iff.2 ⟨hγ, ?_⟩⟩), QuotientGroup.eq.2 ?_⟩
    · rw [hγx]
      exact mul_mem (mul_mem k.property (inv_mem (hLK hl))) (inv_mem (hr q))
    · simpa [Subgroup.mem_subgroupOf, hγx] using hl
  have := Finite.of_surjective _ hsurj
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

/-- **A weighted count of transporters.** Let `L ≤ K`, and let the stabilizer `Γ ∩ x K x⁻¹` be
finite. The sum over representatives `y` of `Γ \ G / L` of the number of `γ ∈ Γ` with
`x⁻¹ * γ * y ∈ K`, with weights `1 / #(Γ ∩ y L y⁻¹)`, is `[K : L]`. If this index is infinite, the
sum has infinite support and both sides are `0`. -/
theorem finsum_inv_natCard_mackeySubgroup_mul_natCard_eq_relIndex {Γ L K : Subgroup G}
    (hLK : L ≤ K) (x : G) [Finite (mackeySubgroup x K Γ)] :
    ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) L, (Nat.card (mackeySubgroup q.out L Γ) : ℚ)⁻¹ *
      (Nat.card {γ : Γ // x⁻¹ * γ * q.out ∈ K} : ℚ) = L.relIndex K := by
  classical
  by_cases hfin : L.IsFiniteRelIndex K
  · -- The sum is a class sum of level `L`, which is `[K : L]` times the class sum of level `K`. To
    -- the latter only the class of `x` contributes, with value `1`.
    let f (y : G) : ℚ := if DoubleCoset.mk Γ K y = DoubleCoset.mk Γ K x then
      (Nat.card (mackeySubgroup y K Γ) : ℚ) else 0
    have hf (y : G) : (Nat.card {γ : Γ // x⁻¹ * γ * y ∈ K} : ℚ) = f y := by
      rw [natCard_inv_mul_mul_mem_eq_ite]
      by_cases h : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y
      · obtain ⟨i⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq h
        simp only [f, ite_eq_left h, ite_eq_left h.symm, Nat.card_congr i.toEquiv]
      · simp only [f, ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero]
    have hf_mk {y z : G} (h : DoubleCoset.mk Γ K y = DoubleCoset.mk Γ K z) : f y = f z := by
      obtain ⟨i⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq h
      simp only [f, h, Nat.card_congr i.toEquiv]
    have hl (γ : G) (hγ : γ ∈ Γ) (g : G) : f (γ * g) = f g :=
      (hf_mk (DoubleCoset.eq.2 ⟨γ, hγ, 1, K.one_mem, by rw [mul_one]⟩)).symm
    have hr (k : G) (hk : k ∈ K) (g : G) : f (g * k) = f g :=
      (hf_mk (DoubleCoset.eq.2 ⟨1, Γ.one_mem, k, hk, by rw [one_mul]⟩)).symm
    have h := doubleCosetClassSum_eq_relIndex_smul_of_le hl hr hLK
    rw [doubleCosetClassSum_ite_natCard_mackeySubgroup Γ K x, doubleCosetClassSum_def,
      nsmul_eq_mul, mul_one] at h
    simpa only [hf, smul_eq_mul] using h
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, not_not] at hfin
    rw [hfin, Nat.cast_zero]
    refine finsum_of_infinite_support fun hsupp ↦ ?_
    -- Every double coset which meets `x K` is in the support.
    refine (isFiniteRelIndex_of_finite_setOf_mk hLK x
      (hsupp.subset ?_)).relIndex_ne_zero hfin
    rintro q ⟨k, hk, hq⟩
    obtain ⟨γ, hγ, l, hl, h_eq⟩ := DoubleCoset.eq.1 (hq.trans (DoubleCoset.out_eq' q).symm)
    have hK : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K q.out :=
      DoubleCoset.eq.2 ⟨γ, hγ, k * l, mul_mem hk (hLK hl), by rw [h_eq]; group⟩
    obtain ⟨i⟩ := nonempty_mulEquiv_mackeySubgroup_of_mk_eq hK
    have := Finite.of_equiv _ i.toEquiv
    have := Finite.of_injective _
      (Subgroup.inclusion_injective (mackeySubgroup_mono_left (s := q.out) (K := Γ) hLK))
    rw [Function.mem_support, natCard_inv_mul_mul_mem_eq_ite, ite_eq_left hK]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne')

variable {Γ : Type*} [Group Γ] {e : Γ →* G}

/-- For injective `e`, the `γ` with `x⁻¹ * e γ * y ∈ K` correspond to the elements of the image of
`e` with this property. -/
private noncomputable def transporterEquiv (he : Function.Injective e) (K : Subgroup G) (x y : G) :
    {γ : Γ // x⁻¹ * e γ * y ∈ K} ≃ {γ : e.range // x⁻¹ * γ * y ∈ K} :=
  (MonoidHom.ofInjective he).toEquiv.subtypeEquiv fun γ ↦ by simp [MonoidHom.ofInjective_apply]

/-- If the stabilizer `e(Γ) ∩ x K x⁻¹` is finite and `e` is injective, there are finitely many `γ`
with `x⁻¹ * e γ * y ∈ K`. -/
theorem finite_setOf_inv_mul_apply_mul_mem (he : Function.Injective e) (K : Subgroup G) (x y : G)
    [Finite (mackeySubgroup x K e.range)] : {γ : Γ | x⁻¹ * e γ * y ∈ K}.Finite := by
  have := finite_inv_mul_mul_mem (s := x) (H := K) (K := e.range) y
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (transporterEquiv he K x y).symm)

/-- **A weighted count of transporters** for an injective homomorphism `e : Γ →* G`, with values in
a field of characteristic zero: over representatives `y` of `e(Γ) \ G / L`, the sum of the numbers
of `γ` with `x⁻¹ * e γ * y ∈ K`, with weights `1 / #(e(Γ) ∩ y L y⁻¹)`, is `[K : L]`. -/
theorem sum_inv_natCard_mackeySubgroup_mul_ncard_eq_relIndex {A : Type*} [Field A] [CharZero A]
    (he : Function.Injective e) {L K : Subgroup G} (hLK : L ≤ K)
    [Fintype (DoubleCoset.Quotient (e.range : Set G) L)] (x : G)
    [Finite (mackeySubgroup x K e.range)] :
    ∑ q : DoubleCoset.Quotient (e.range : Set G) L,
      (Nat.card (mackeySubgroup q.out L e.range) : A)⁻¹ *
        ({γ : Γ | x⁻¹ * e γ * q.out ∈ K}.ncard : A) = L.relIndex K := by
  have h := finsum_inv_natCard_mackeySubgroup_mul_natCard_eq_relIndex (Γ := e.range) hLK x
  rw [finsum_eq_sum_of_fintype] at h
  have h' := congrArg (Rat.cast : ℚ → A) h
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Nat.card_congr (transporterEquiv he K x q.out), ← Nat.card_coe_set_eq]
  -- Both sides count the subtype of the `γ` with `x⁻¹ * e γ * q.out ∈ K`.
  rfl

end Transporter

/-! ### Pairs of finite type -/

section FiniteType

variable [TopologicalSpace G]

/-- **`(Γ, K)` has finite type**: `K` is compact and open, `Γ \ G / K` is finite, and every
stabiliser `Γ ∩ g K g⁻¹` is finite. For `G` the finite adelic points of a reductive group compact at
infinity, `Γ` its rational points and `K` a compact open subgroup, this holds by reduction
theory. -/
structure HasFiniteType (Γ K : Subgroup G) : Prop where
  /-- `K` is open. -/
  isOpen : IsOpen (K : Set G)
  /-- `K` is compact. -/
  isCompact : IsCompact (K : Set G)
  /-- There are finitely many classes `Γ g K`. -/
  finite_doubleCoset : Finite (DoubleCoset.Quotient (Γ : Set G) K)
  /-- Every stabiliser `Γ ∩ g K g⁻¹` is finite. -/
  finite_mackeySubgroup (g : G) : Finite (mackeySubgroup g K Γ)

variable {Γ K J : Subgroup G}

/-- The mass of a class set of finite type is positive. -/
theorem HasFiniteType.orbitMass_pos (h : HasFiniteType Γ K) : 0 < orbitMass K (G ⧸ Γ) := by
  have := h.finite_doubleCoset
  have := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq',
    finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun q _ ↦ ?_) Finset.univ_nonempty
  have := h.finite_mackeySubgroup q.out
  exact inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)

end FiniteType

/-! ### Class integrals -/

section ClassIntegral

variable (Γ K : Subgroup G)

/-- **The class integral** `I_{Γ,K}(f) = [K : J]⁻¹ S_{Γ,J}(f)` with
`J = K ∩ rightTranslationStabilizer f`.
For `(Γ, K)` of finite type and `f` left `Γ`-invariant with open stabiliser it is the integral of
`f` over `Γ \ G` for the Haar measure with `vol K = 1`, and any open `J ⊂ K` fixing `f` may be used
(`TauCeti.classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum`). -/
noncomputable def classIntegral (f : G → W) : W :=
  ((rightTranslationStabilizer f ⊓ K).relIndex K : ℚ)⁻¹ •
    doubleCosetClassSum Γ (rightTranslationStabilizer f ⊓ K) f

theorem classIntegral_def (f : G → W) :
    classIntegral Γ K f =
      ((rightTranslationStabilizer f ⊓ K).relIndex K : ℚ)⁻¹ •
        doubleCosetClassSum Γ (rightTranslationStabilizer f ⊓ K) f :=
  (rfl)

variable {Γ K}

/-- **The class integral at any level.** For `f` left invariant under `Γ` and `J ⊂ K` of finite
index fixing `f`, `I_{Γ,K}(f) = [K : J]⁻¹ S_{Γ,J}(f)`. -/
theorem classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) {J : Subgroup G} (hJK : J ≤ K)
    (hJf : J ≤ rightTranslationStabilizer f) [J.IsFiniteRelIndex K] :
    classIntegral Γ K f = (J.relIndex K : ℚ)⁻¹ • doubleCosetClassSum Γ J f := by
  -- `J ≤ S = rightTranslationStabilizer f ⊓ K`, `S_{Γ,J}(f) = [S : J] S_{Γ,S}(f)` and
  -- `[K : J] = [K : S][S : J]`.
  set S := rightTranslationStabilizer f ⊓ K
  have hJS : J ≤ S := le_inf hJf hJK
  have hSK : S ≤ K := inf_le_right
  have : J.IsFiniteRelIndex S := ⟨fun h ↦ J.relIndex_ne_zero
    (by rw [← Subgroup.relIndex_mul_relIndex J S K hJS hSK, h, zero_mul])⟩
  have h_sum : doubleCosetClassSum Γ J f = J.relIndex S • doubleCosetClassSum Γ S f :=
    doubleCosetClassSum_eq_relIndex_smul_of_le hl
      (fun k hk ↦ mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 hk).1) hJS
  rw [h_sum, classIntegral_def, ← Subgroup.relIndex_mul_relIndex J S K hJS hSK,
    inv_natCast_mul_smul_nsmul Subgroup.relIndex_ne_zero]

/-- At a finite-index level `J` fixing the left `Γ`-invariant function `f`, the index-scaled
class integral of `c • f` is `c` times the weighted class sum at `J`. -/
theorem relIndex_smul_classIntegral_smul {R : Type*} [Semiring R] [IsDomain R] [Module R W]
    [Module.IsTorsionFree R W] (c : R) {f : G → W} {J : Subgroup G}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hJK : J ≤ K)
    (hJf : J ≤ rightTranslationStabilizer f) [J.IsFiniteRelIndex K] :
    (J.relIndex K : R) • classIntegral Γ K (c • f) = c • doubleCosetClassSum Γ J f := by
  have hr : J ≤ rightTranslationStabilizer (c • f) := fun j hj ↦
    mem_rightTranslationStabilizer.mpr fun g ↦
      congrArg (c • ·) (mem_rightTranslationStabilizer.mp (hJf hj) g)
  rw [Nat.cast_smul_eq_nsmul, classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
    (fun γ hγ g ↦ by simp only [Pi.smul_apply, hl γ hγ g]) hJK hr,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero), one_smul,
    doubleCosetClassSum_smul]

/-- **Scalar multiplication commutes with the class integral**, for a scalar ring without zero
divisors acting on `W` without torsion. No invariance of `f` is needed: a nonzero scalar does not
change the stabiliser of `f`. -/
@[simp]
theorem classIntegral_smul {R : Type*} [Semiring R] [IsDomain R] [Module R W]
    [Module.IsTorsionFree R W] (c : R) (f : G → W) :
    classIntegral Γ K (c • f) = c • classIntegral Γ K f := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [classIntegral_def, doubleCosetClassSum_def]
  have hstab : rightTranslationStabilizer (c • f) = rightTranslationStabilizer f := by
    ext k
    simp only [mem_rightTranslationStabilizer, Pi.smul_apply]
    exact forall_congr' fun g ↦ (smul_right_injective W hc).eq_iff
  rw [classIntegral_def, classIntegral_def, hstab, doubleCosetClassSum_smul, smul_comm]

/-- If `K` fixes `f`, the class integral is the class sum. -/
theorem classIntegral_eq_doubleCosetClassSum {f : G → W} (hK : K ≤ rightTranslationStabilizer f) :
    classIntegral Γ K f = doubleCosetClassSum Γ K f := by
  simp [classIntegral_def, inf_eq_right.2 hK]

/-- **The class integral is positive** on a nonnegative left `Γ`-invariant function with values in
an ordered `ℚ`-module that is positive somewhere, when its level `J = Stab f ∩ K` has finite index
in `K`, finitely many classes and a finite stabiliser `Γ ∩ g₀ J g₀⁻¹` at a point `g₀` where it
is positive. -/
theorem classIntegral_pos_of_finite [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulStrictMono ℚ W] {f : G → W} [(rightTranslationStabilizer f ⊓ K).IsFiniteRelIndex K]
    [Finite (DoubleCoset.Quotient (Γ : Set G) (rightTranslationStabilizer f ⊓ K))]
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h_nonneg : ∀ g, 0 ≤ f g) {g₀ : G} (h_pos : 0 < f g₀)
    (hfin : Finite (mackeySubgroup g₀ (rightTranslationStabilizer f ⊓ K) Γ)) :
    0 < classIntegral Γ K f := by
  rw [classIntegral_def]
  exact smul_pos (inv_pos.2 (Nat.cast_pos.2 Subgroup.relIndex_pos))
    (doubleCosetClassSum_pos hl
      (fun g k hk ↦ mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 hk).1 g) h_nonneg h_pos
      hfin)

omit [Module ℚ W] in
/-- A finite sum of left `Γ`-invariant functions is left `Γ`-invariant. -/
theorem finsetSum_apply_mul_left {α : Type*} {s : Finset α} {f : α → G → W}
    (hl : ∀ a ∈ s, ∀ γ ∈ Γ, ∀ g, f a (γ * g) = f a g) :
    ∀ γ ∈ Γ, ∀ g, (∑ a ∈ s, f a) (γ * g) = (∑ a ∈ s, f a) g := fun γ hγ g ↦ by
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦ hl a ha γ hγ g

omit [Module ℚ W] in
/-- A subgroup fixing each of finitely many functions on the right fixes their sum. -/
theorem le_rightTranslationStabilizer_finsetSum {α : Type*} {s : Finset α} {f : α → G → W}
    {J : Subgroup G} (hJ : ∀ a ∈ s, J ≤ rightTranslationStabilizer (f a)) :
    J ≤ rightTranslationStabilizer (∑ a ∈ s, f a) := fun _ hk ↦
  mem_rightTranslationStabilizer.2 fun g ↦ by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ mem_rightTranslationStabilizer.1 (hJ a ha hk) g

/-- **The class integral commutes with finite sums.** Let `Γ \ G / K` be finite and let each `f a`,
`a ∈ s`, be left invariant under `Γ` and fixed by right translation by a subgroup of finite index
in `K`. The subgroups fixing the individual `f a` may differ. -/
theorem classIntegral_finsetSum [Finite (DoubleCoset.Quotient (Γ : Set G) K)] {α : Type*}
    (s : Finset α) {f : α → G → W} (hl : ∀ a ∈ s, ∀ γ ∈ Γ, ∀ g, f a (γ * g) = f a g)
    (hf : ∀ a ∈ s, (rightTranslationStabilizer (f a)).IsFiniteRelIndex K) :
    classIntegral Γ K (∑ a ∈ s, f a) = ∑ a ∈ s, classIntegral Γ K (f a) := by
  -- Evaluate every class integral at the common level `J = (⋂_{a ∈ s} Stab (f a)) ∩ K`.
  set J := (⨅ a : s, rightTranslationStabilizer (f a)) ⊓ K
  have hJK : J ≤ K := inf_le_right
  have hJf (a : α) (ha : a ∈ s) : J ≤ rightTranslationStabilizer (f a) :=
    inf_le_left.trans (iInf_le (fun b : s ↦ rightTranslationStabilizer (f b)) ⟨a, ha⟩)
  have : J.IsFiniteRelIndex K := ⟨by
    rw [Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_iInf_ne_zero fun a ↦ (hf a a.property).relIndex_ne_zero⟩
  have := finite_doubleCosetQuotient_of_isFiniteRelIndex Γ J K
  rw [classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum (finsetSum_apply_mul_left hl) hJK
      (le_rightTranslationStabilizer_finsetSum hJf),
    doubleCosetClassSum_finsetSum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha ↦
    (classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum (hl a ha) hJK (hJf a ha)).symm

/-- **Jointly invariant class integrals at a free level.** Let `Γ \ G / K` be finite and the level
`K` free: every stabilizer `Γ ∩ g K g⁻¹` is trivial. Let each `f a`, `a ∈ s`, be left invariant
under `Γ` and fixed by right translation by a subgroup of finite index in `K`, and let the sum
`∑ a ∈ s, f a` be right invariant under `K`. Then the sum of the class integrals `I_{Γ, K}(f a)` is
the unweighted sum, over the classes `q` in `Γ \ G / K`, of `∑ a ∈ s, f a` at the chosen
representative `c q`. -/
theorem sum_classIntegral_eq_finsum [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (hfree : ∀ g, mackeySubgroup g K Γ = ⊥) {α : Type*}
    (s : Finset α) {f : α → G → W} (hl : ∀ a ∈ s, ∀ γ ∈ Γ, ∀ g, f a (γ * g) = f a g)
    (hf : ∀ a ∈ s, (rightTranslationStabilizer (f a)).IsFiniteRelIndex K)
    (hr : ∀ k ∈ K, ∀ g, ∑ a ∈ s, f a (g * k) = ∑ a ∈ s, f a g)
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q) :
    ∑ a ∈ s, classIntegral Γ K (f a) = ∑ᶠ q, ∑ a ∈ s, f a (c q) := by
  have hr_sum : ∀ k ∈ K, ∀ g, (∑ a ∈ s, f a) (g * k) = (∑ a ∈ s, f a) g := fun k hk g ↦ by
    simpa only [Finset.sum_apply] using hr k hk g
  rw [← classIntegral_finsetSum s hl hf,
    classIntegral_eq_doubleCosetClassSum fun k hk ↦ mem_rightTranslationStabilizer.2 (hr_sum k hk),
    doubleCosetClassSum_eq_finsum (finsetSum_apply_mul_left hl) hr_sum c hc]
  simp only [hfree, Nat.card_unique, Nat.cast_one, inv_one, one_smul, Finset.sum_apply]

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The class integral is additive** on left `Γ`-invariant functions with open stabilisers, for
`(Γ, K)` of finite type. -/
theorem classIntegral_add (hK : HasFiniteType Γ K) {f f' : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hl' : ∀ γ ∈ Γ, ∀ g, f' (γ * g) = f' g)
    (hf : IsOpen (rightTranslationStabilizer f : Set G))
    (hf' : IsOpen (rightTranslationStabilizer f' : Set G)) :
    classIntegral Γ K (f + f') = classIntegral Γ K f + classIntegral Γ K f' := by
  have := hK.finite_doubleCoset
  have h := classIntegral_finsetSum (Γ := Γ) (K := K) Finset.univ (f := ![f, f'])
    (Fin.forall_fin_two.2 ⟨fun _ ↦ hl, fun _ ↦ hl'⟩)
    (Fin.forall_fin_two.2 ⟨fun _ ↦ Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hf hK.isCompact,
      fun _ ↦ Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hf' hK.isCompact⟩)
  simpa [Fin.sum_univ_two] using h

/-- **Additive maps commute with the class integral**, for `(Γ, K)` of finite type and `f` with open
stabiliser. -/
theorem map_classIntegral (hK : HasFiniteType Γ K) (φ : W →+ W') {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hf : IsOpen (rightTranslationStabilizer f : Set G)) :
    φ (classIntegral Γ K f) = classIntegral Γ K (φ ∘ f) := by
  have : (rightTranslationStabilizer f ⊓ K).IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (hf.inter hK.isOpen) hK.isCompact
  have := hK.finite_doubleCoset
  have := finite_doubleCosetQuotient_of_isFiniteRelIndex Γ (rightTranslationStabilizer f ⊓ K) K
  rw [classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum (f := φ ∘ f)
      (J := rightTranslationStabilizer f ⊓ K) (fun γ hγ g ↦ by simp [hl γ hγ]) inf_le_right
      (fun k hk ↦ rightTranslationStabilizer_le_comp f φ (Subgroup.mem_inf.1 hk).1),
    classIntegral_def, map_rat_smul, map_doubleCosetClassSum]

omit [SeparatelyContinuousMul G] in
/-- For `(Γ, K)` of finite type and `M ⊂ K` with `b⁻¹ M b ⊂ K`, both of finite index,
`[K : M] = [K : b⁻¹ M b]`: both indices are `S_{Γ,M}(1) / S_{Γ,K}(1)`, the class set of `K` having
positive mass. -/
private theorem relIndex_eq_relIndex_conj (hK : HasFiniteType Γ K) {M : Subgroup G} (b : G)
    (hMK : M ≤ K) (hbM : MulAut.conj b⁻¹ • M ≤ K) [M.IsFiniteRelIndex K]
    [(MulAut.conj b⁻¹ • M).IsFiniteRelIndex K] :
    M.relIndex K = (MulAut.conj b⁻¹ • M).relIndex K := by
  have h₁ := doubleCosetClassSum_eq_relIndex_smul_of_le (Γ := Γ) (f := fun _ : G ↦ (1 : ℚ))
    (by simp) (by simp) hMK
  have h₂ := doubleCosetClassSum_comp_mul_right (Γ := Γ) (f := fun _ : G ↦ (1 : ℚ)) (by simp)
    (by simp) b hbM
  rw [h₁, doubleCosetClassSum_one, nsmul_eq_mul, nsmul_eq_mul] at h₂
  exact_mod_cast mul_right_cancel₀ hK.orbitMass_pos.ne' h₂

/-- **The class integral is invariant under right translation**: for `(Γ, K)` of finite type and
`f` left `Γ`-invariant with open stabiliser, `I_{Γ,K}(g ↦ f (g b)) = I_{Γ,K}(f)`. -/
theorem classIntegral_comp_mul_right (hK : HasFiniteType Γ K) {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hf : IsOpen (rightTranslationStabilizer f : Set G))
    (b : G) :
    classIntegral Γ K (fun g ↦ f (g * b)) = classIntegral Γ K f := by
  -- Compute at `J = Stab f ∩ K` and at `M = K ∩ b J b⁻¹`, which fixes `f (· b)`, with
  -- `b⁻¹ M b ⊂ J`; the indices match by `relIndex_eq_relIndex_conj`.
  set J := rightTranslationStabilizer f ⊓ K
  have hJK : J ≤ K := inf_le_right
  have hJ_open : IsOpen (J : Set G) := hf.inter hK.isOpen
  set M := K ⊓ MulAut.conj b • J
  have hM_open : IsOpen (M : Set G) :=
    hK.isOpen.inter ((Subgroup.isOpen_map_conj_iff b).2 hJ_open)
  have hbM_open : IsOpen ((MulAut.conj b⁻¹ • M : Subgroup G) : Set G) :=
    (Subgroup.isOpen_map_conj_iff b⁻¹).2 hM_open
  have hbM : MulAut.conj b⁻¹ • M ≤ J := fun x hx ↦ by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
    have := (Subgroup.mem_inf.1 hx).2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [MulAut.smul_def, mul_assoc] using this
  have hJ_cpt : IsCompact (J : Set G) :=
    hK.isCompact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hJ_open) hJK
  have : M.IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hM_open hK.isCompact
  have : J.IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hJ_open hK.isCompact
  have : (MulAut.conj b⁻¹ • M).IsFiniteRelIndex J :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hbM_open hJ_cpt
  have : (MulAut.conj b⁻¹ • M).IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hbM_open hK.isCompact
  have h_index := relIndex_eq_relIndex_conj hK b inf_le_left (hbM.trans hJK)
  rw [← Subgroup.relIndex_mul_relIndex _ J K hbM hJK] at h_index
  have hMf : M ≤ rightTranslationStabilizer fun g ↦ f (g * b) := fun k hk ↦
      mem_rightTranslationStabilizer.2 fun g ↦ by
        have h := (Subgroup.mem_inf.1 hk).2
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h
        simpa [MulAut.smul_def, mul_assoc] using
          mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 h).1 (g * b)
  rw [classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
      (fun γ hγ g ↦ by simp [mul_assoc, hl γ hγ]) inf_le_left hMf,
    doubleCosetClassSum_comp_mul_right hl
      (fun k hk g ↦ mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 hk).1 g) b hbM,
    classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum hl hJK inf_le_left, h_index,
    inv_natCast_mul_smul_nsmul Subgroup.relIndex_ne_zero]

/-- **The class integral is positive** on a nonnegative function with values in an ordered
`ℚ`-module, left invariant under `Γ` with open stabiliser, that is positive somewhere, for `(Γ, K)`
of finite type. -/
theorem classIntegral_pos [PartialOrder W] [IsOrderedAddMonoid W] [PosSMulStrictMono ℚ W]
    (hK : HasFiniteType Γ K) {f : G → W}
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hf : IsOpen (rightTranslationStabilizer f : Set G))
    (h_nonneg : ∀ g, 0 ≤ f g) {g₀ : G} (h_pos : 0 < f g₀) : 0 < classIntegral Γ K f := by
  have hJK : rightTranslationStabilizer f ⊓ K ≤ K := inf_le_right
  have : (rightTranslationStabilizer f ⊓ K).IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (hf.inter hK.isOpen) hK.isCompact
  have := hK.finite_doubleCoset
  have := finite_doubleCosetQuotient_of_isFiniteRelIndex Γ (rightTranslationStabilizer f ⊓ K) K
  -- The stabiliser `Γ ∩ g₀ J g₀⁻¹` lies in `Γ ∩ g₀ K g₀⁻¹`, so it is finite.
  refine classIntegral_pos_of_finite hl h_nonneg h_pos ?_
  have := hK.finite_mackeySubgroup g₀
  exact Finite.of_injective _ (Subgroup.inclusion_injective (mackeySubgroup_mono_left hJK))

end ClassIntegral

end TauCeti
