/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Twist
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.TwistingChainSystem

/-!
# Twisting chain systems weighted by a multiplicative character of the spaces

Let `S` be a twisting chain system on spaces `M x y` with composition maps
`ι x z y : M x z × M z y → M x y` (`TauCeti.TwistingChainSystem`), with coefficients in a
commutative ring `R`. Let `w x y : M x y → R` be weights which are constant along paths and
multiplicative along the composition maps, `w x y (ι x z y (u, v)) = w x z u * w z y v`. Scaling
each cube `σ` of `M x y` by the weight `w x y (σ 0)` of its origin
(`TauCeti.cubicalChainSumTwist`) carries the chains of `S` to those of another twisting
chain system, the **twist** of `S` by `w` (`TauCeti.TwistingChainSystem.twist`):

* twisting commutes with the boundary, since the weights are constant along paths;
* it is multiplicative for the pairings `ι_* (a × b)`, since the origin of a product cube is the
  pair of the origins.

A local system of rank one on a manifold gives such weights on the spaces of trajectories of a
pseudo-gradient, by its holonomy along the trajectories. For the orientation local system the
weights are signs, and they record by how much the orientations of the trajectory spaces of the
opposite function differ from those of the given one.

If the weights come from a character `χ` of a topological monoid `G`, through multiplicative
evaluation maps `q x y : M x y → G`, then the twisting cocycle of the twist is the twisting cocycle
of `S` pushed forward along the twist by `χ` of the chain algebra of `G`
(`TauCeti.TwistingChainSystem.twistingCocycle_twist`).

## Main definitions

* `TauCeti.TwistingChainSystem.twist`: the twist of a twisting chain system by weights.

## Main results

* `TauCeti.cubicalChainSumTwist_cubicalChainSumPairing`: the twist by multiplicative weights is
  compatible with pairings.
* `TauCeti.TwistingChainSystem.twist_one`, `TauCeti.TwistingChainSystem.twist_twist`: the twists
  by the constant weights `1` and by a product of weights.
* `TauCeti.TwistingChainSystem.twistingCocycle_twist`: the twisting cocycle of a twist.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 and Chapter 9.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

/-! ### The twist of pairings -/

section PairingTwist

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type*} [CommRing R]

/-- **The twist by multiplicative weights is compatible with pairings**: if
`w (f (x, y)) = u x * v y`, the twist by `w` of the pairing `f_* (a × b)` is the pairing of the
twists of `a` by `u` and of `b` by `v`. -/
theorem cubicalChainSumTwist_cubicalChainSumPairing (f : C(X × Y, Z)) {w : Z → R} {u : X → R}
    {v : Y → R} (h : ∀ x y, w (f (x, y)) = u x * v y) (a : normalizedCubicalChainAlgebra X R)
    (b : normalizedCubicalChainAlgebra Y R) :
    cubicalChainSumTwist w (cubicalChainSumPairing R f a b) =
      cubicalChainSumPairing R f (cubicalChainSumTwist u a) (cubicalChainSumTwist v b) := by
  -- On chains of dimensions `p` and `q`: the origin of a product cube is the pair of the origins.
  have key (p q : ℕ) : (crossProduct X Y R p q).compr₂
      (NormalizedCubicalChain.twist w (p + q) ∘ₗ map R f (p + q)) =
        ((crossProduct X Y R p q).compl₁₂ (NormalizedCubicalChain.twist u p)
          (NormalizedCubicalChain.twist v q)).compr₂ (map R f (p + q)) :=
    linearMap_ext fun c ↦ linearMap_ext fun d ↦ by
      have h0 : f (SingularCube.crossProduct c d 0) = f (c 0, d 0) := by
        rw [SingularCube.crossProduct_apply]
        rfl
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        crossProduct_ofCube, map_ofCube, twist_ofCube, map_smul, LinearMap.smul_apply,
        ContinuousMap.comp_apply, h0, h, smul_smul]
      rw [mul_comm (u (c 0))]
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | of p c =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | of q d =>
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, cubicalChainSumPairing_lof_lof,
        cubicalChainSumTwist_lof, cubicalChainSumTwist_lof, cubicalChainSumTwist_lof,
        cubicalChainSumPairing_lof_lof]
      exact congrArg _ (LinearMap.congr_fun (LinearMap.congr_fun (key p q) c) d)

end PairingTwist

/-! ### The twist of a twisting chain system -/

namespace TwistingChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R]

section Twist

variable (S : TwistingChainSystem ind ι R) (w : ∀ x y, M x y → R)
  (hw : ∀ x y ⦃u v : M x y⦄, Joined u v → w x y u = w x y v)
  (hwι : ∀ x z y (u : M x z) (v : M z y), w x y (ι x z y (u, v)) = w x z u * w z y v)

/-- **The twist of a twisting chain system** by weights `w x y : M x y → R` which are constant along
paths and multiplicative along the composition maps: every cube of the chain of `(x, y)` is scaled
by the weight of its origin. -/
def twist : TwistingChainSystem ind ι R where
  chain x y := cubicalChainSumTwist (w x y) (S.chain x y)
  mem_graded x y := cubicalChainSumTwist_mem _ (S.mem_graded x y)
  twisting x y := by
    rw [cubicalChainDifferential_cubicalChainSumTwist (hw x y), S.twisting, twistingChainSum_def,
      twistingChainSum_def, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_zsmul_unit, cubicalChainSumTwist_cubicalChainSumPairing _ (hwι x z y)]

/-- The chains of the twist by `w` are the twists of the chains by the weights `w x y`. -/
@[simp]
theorem twist_chain (x y : P) :
    (S.twist w hw hwι).chain x y = cubicalChainSumTwist (w x y) (S.chain x y) :=
  (rfl)

/-- **The `0`-chains of a twist**: the coefficient of a point `u` of `M x y` is multiplied by its
weight. -/
theorem zeroEquiv_twist_chain (x y : P) (u : M x y) :
    zeroEquiv (M x y) R ((S.twist w hw hwι).chain x y 0) u =
      w x y u * zeroEquiv (M x y) R (S.chain x y 0) u := by
  rw [twist_chain, cubicalChainSumTwist_apply]
  generalize S.chain x y 0 = c
  obtain ⟨g, rfl⟩ := (zeroEquiv (M x y) R).symm.surjective c
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp only [map_add, add_apply, hg, hg', _root_.mul_add]
  | single v r =>
    rw [zeroEquiv_symm_single, map_smul, twist_ofCube, SingularCube.point_apply, map_smul,
      map_smul, zeroEquiv_ofCube_point]
    by_cases h : v = u
    · subst h
      simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne' h]

/-- The twist by the constant weights `1` is the identity. -/
@[simp]
theorem twist_one :
    S.twist (fun _ _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ (_root_.mul_one 1).symm) = S :=
  ext fun x y ↦ by rw [twist_chain, cubicalChainSumTwist_one, LinearMap.id_apply]

/-- **Twists compose**: the twist by `w` followed by that by `w'` is the twist by the pointwise
products `w' x y * w x y`. -/
theorem twist_twist (w' : ∀ x y, M x y → R)
    (hw' : ∀ x y ⦃u v : M x y⦄, Joined u v → w' x y u = w' x y v)
    (hwι' : ∀ x z y (u : M x z) (v : M z y), w' x y (ι x z y (u, v)) = w' x z u * w' z y v) :
    (S.twist w hw hwι).twist w' hw' hwι' =
      S.twist (fun x y ↦ w' x y * w x y)
        (fun x y _ _ h ↦ by rw [Pi.mul_apply, Pi.mul_apply, hw' x y h, hw x y h])
        (fun x z y u v ↦ by
          simp only [Pi.mul_apply, hwι' x z y, hwι x z y]
          exact mul_mul_mul_comm _ _ _ _) :=
  ext fun x y ↦ by
    rw [twist_chain, twist_chain, twist_chain, ← cubicalChainSumTwist_comp, LinearMap.comp_apply]

end Twist

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {q : ∀ x y, C(M x y, G)}

/-- **The twisting cocycle of a twist.** Let `χ` be a path-constant character of the topological
monoid `G`, and `q x y : M x y → G` multiplicative evaluation maps. The twisting cocycle of the
twist of `S` by the weights `χ ∘ q x y` is the twisting cocycle of `S` pushed forward along the
twist by `χ` of the chain algebra `C^□_*(G; R)`. -/
theorem twistingCocycle_twist (S : TwistingChainSystem ind ι R) (χ : G →* R)
    (hχ : ∀ ⦃g h : G⦄, Joined g h → χ g = χ h)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v) :
    (S.twist (fun x y ↦ χ ∘ q x y) (fun x y _ _ h ↦ hχ (h.map (q x y).continuous))
        (fun x z y u v ↦ by
          simp only [Function.comp_apply, hq x z y, _root_.map_mul])).twistingCocycle q hq =
      (S.twistingCocycle q hq).map (cubicalChainTwist R χ hχ) :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.map_m, twistingCocycle_m, twistingCocycle_m, twist_chain,
      cubicalChainSumMap_cubicalChainSumTwist, cubicalChainTwist_eq_cubicalChainSumTwist]

end TwistingChainSystem

end TauCeti
