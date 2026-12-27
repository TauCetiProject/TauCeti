/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom

/-!
# Twisting the chain algebra of a monoid by a path-constant character

Let `G` be a topological monoid and `χ : G →* R` a monoid homomorphism into the multiplicative
monoid of a commutative ring which is constant along paths (`Joined x y → χ x = χ y`).  Scaling
each singular cube `σ` by `χ (σ 0)`, the value of `χ` at its origin, is a linear endomorphism of
the cubical chains (`TauCeti.CubicalChain.twist`).  It preserves degenerate chains, so it descends
to the normalized chains, and it is a morphism of DG algebras of `C^□_*(G; R)`
(`TauCeti.cubicalChainTwist`):

* it fixes the unit, since the unit is the `0`-cube at `1` and `χ 1 = 1`;
* it is multiplicative, since the origin of a product cube is the product of the origins;
* it commutes with the boundary, since `χ` takes the same value at every point of a cube, the
  cube being path connected.

The same scaling, applied dimension by dimension to the direct sum `⨁ n, C^□_n(X; R)` of the
chains of any space, is the twist by an arbitrary weight `w : X → R`
(`TauCeti.cubicalChainSumTwist`); it is a chain map when `w` is constant along paths, and on the
chain algebra of `G` the twist by `χ` is the twist by its values
(`TauCeti.cubicalChainTwistAlgHom_apply`).

Twisting is multiplicative in the character (`TauCeti.cubicalChainTwist_mul`), so a
character with values in the units `Rˣ` gives an automorphism. Twisting is natural: pushing
chains forward along a map `f` turns the twist by `w ∘ f` into the twist by `w`
(`TauCeti.NormalizedCubicalChain.map_comp_twist`), and for a continuous monoid homomorphism this
holds for the induced morphism of DG algebras
(`TauCeti.cubicalChainDGAlgHom_comp_cubicalChainTwist`).  Twisting also commutes with change of
coefficients: along a ring homomorphism `φ : R →+* S`, the twist by `w` becomes the twist by
`φ ∘ w` (`TauCeti.NormalizedCubicalChain.mapRingHom_twist`).  For the Moore loop space this is
the map `Φ^L` of the source's §2.3, attached to a rank-one local system `L`.

## Main definitions

* `TauCeti.CubicalChain.twist χ n`: the twist of unnormalized `n`-chains.
* `TauCeti.NormalizedCubicalChain.twist χ n`: the twist of normalized `n`-chains.
* `TauCeti.cubicalChainSumTwist w`: the twist by a weight of the direct sum of the chains of a
  space.
* `TauCeti.cubicalChainTwist χ hχ`: the twist as a morphism of DG algebras.

## Main results

* `TauCeti.NormalizedCubicalChain.twist_map_crossProduct`: the twist by multiplicative weights is
  compatible with push-forwards of cross products; `TauCeti.NormalizedCubicalChain.twist_mul` is
  its case for the Pontryagin product.
* `TauCeti.NormalizedCubicalChain.zeroEquiv_twist`: the twist multiplies the coefficient of a point
  in a `0`-chain by its weight; `TauCeti.zeroEquiv_cubicalChainSumTwist_apply_zero` is the version
  for the direct sum.
* `TauCeti.cubicalChainDifferential_cubicalChainSumTwist`: the twist by a path-constant weight is
  a chain map.
* `TauCeti.cubicalChainSumMap_cubicalChainSumTwist`: the twist is natural in the space.
* `TauCeti.cubicalChainTwist_eq_cubicalChainSumTwist`: the twist by a character is the twist by
  its values.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

noncomputable section

open Finsupp unitInterval

namespace TauCeti

variable {G : Type*} [TopologicalSpace G] {R : Type*} [CommRing R]

namespace CubicalChain

variable (w : G → R)

/-- The **twist** of cubical `n`-chains by a weight `w : G → R`: a cube `σ` is scaled by the weight
`w (σ 0)` of its origin. -/
def twist (n : ℕ) : CubicalChain G R n →ₗ[R] CubicalChain G R n :=
  linearCombination R fun c ↦ single c (w (c 0))

@[simp]
theorem twist_single {n : ℕ} (c : SingularCube G n) (a : R) :
    twist w n (single c a) = single c (w (c 0) * a) := by
  rw [twist, linearCombination_single, smul_single, smul_eq_mul, mul_comm]

/-- The twist preserves the degenerate chains. -/
theorem twist_mem_degenerate {n : ℕ} {g : CubicalChain G R n}
    (hg : g ∈ degenerate G R n) : twist w n g ∈ degenerate G R n := by
  refine degenerate_induction (R := R) (P := fun g ↦ twist w n g ∈ degenerate G R n) ?_ ?_ ?_ ?_ hg
  · rw [map_zero]
    exact zero_mem _
  · intro c hc
    rw [twist_single]
    exact single_mem_degenerate R hc _
  · intro f g hf hg
    rw [map_add]
    exact add_mem hf hg
  · intro r f hf
    rw [map_smul]
    exact Submodule.smul_mem _ r hf

/-- Change of coefficients along `φ : R →+* S` turns the twist by a weight `w` into the twist by
`φ ∘ w`. -/
theorem mapRingHom_twist {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} (g : CubicalChain G R n) :
    mapRingHom G φ n (twist w n g) = twist (φ ∘ w) n (mapRingHom G φ n g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single c a => simp only [twist_single, mapRingHom_single, Function.comp_apply, map_mul]

end CubicalChain

namespace NormalizedCubicalChain

variable (w : G → R)

/-- The twist of normalized cubical `n`-chains by a weight `w : G → R`. -/
def twist (n : ℕ) : NormalizedCubicalChain G R n →ₗ[R] NormalizedCubicalChain G R n :=
  Submodule.mapQ _ _ (CubicalChain.twist w n) fun _ ↦ CubicalChain.twist_mem_degenerate w

@[simp]
theorem twist_mk {n : ℕ} (g : CubicalChain G R n) :
    twist w n (Submodule.Quotient.mk g) = Submodule.Quotient.mk (CubicalChain.twist w n g) :=
  Submodule.mapQ_apply _ _ _ g

/-- The twist of the class of a cube scales it by the weight of its origin. -/
@[simp]
theorem twist_ofCube {n : ℕ} (c : SingularCube G n) :
    twist w n (ofCube G R c) = w (c 0) • ofCube G R c := by
  rw [ofCube_def, twist_mk, CubicalChain.twist_single, _root_.mul_one, ← Submodule.Quotient.mk_smul,
    smul_single_one]

/-- **The twist of a `0`-chain** multiplies the coefficient of a point `x` by its weight. -/
@[simp]
theorem zeroEquiv_twist (c : NormalizedCubicalChain G R 0) (x : G) :
    zeroEquiv G R (twist w 0 c) x = w x * zeroEquiv G R c x := by
  obtain ⟨g, rfl⟩ := (zeroEquiv G R).symm.surjective c
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp only [map_add, add_apply, hg, hg', _root_.mul_add]
  | single y r =>
    rw [zeroEquiv_symm_single, map_smul, twist_ofCube, SingularCube.point_apply, map_smul,
      map_smul, zeroEquiv_ofCube_point]
    by_cases h : y = x
    · subst h
      simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne' h]

/-- Twisting is multiplicative in the weight. -/
theorem twist_comp (w w' : G → R) (n : ℕ) :
    twist w n ∘ₗ twist w' n = twist (w * w') n :=
  linearMap_ext fun c ↦ by
    simp [smul_smul, mul_comm (w (c 0))]

/-- The twist by the constant weight `1` is the identity. -/
@[simp]
theorem twist_one (n : ℕ) : twist (1 : G → R) n = LinearMap.id :=
  linearMap_ext fun c ↦ by simp

/-- Change of coefficients along `φ : R →+* S` turns the twist by a weight `w` into the twist by
`φ ∘ w`. -/
theorem mapRingHom_twist {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (g : NormalizedCubicalChain G R n) :
    mapRingHom G φ n (twist w n g) = twist (φ ∘ w) n (mapRingHom G φ n g) := by
  induction g using Submodule.Quotient.induction_on with
  | H g => rw [twist_mk, mapRingHom_mk, mapRingHom_mk, twist_mk, CubicalChain.mapRingHom_twist]

/-- Pushing chains forward along `f` turns the twist by the weight `w ∘ f` into the twist by `w`. -/
theorem map_comp_twist {G' : Type*} [TopologicalSpace G'] (f : C(G, G')) (w : G' → R) (n : ℕ) :
    map R f n ∘ₗ twist (w ∘ f) n = twist w n ∘ₗ map R f n :=
  linearMap_ext fun c ↦ by simp

variable {w}

/-- For a weight constant along paths, the twist commutes with the boundary. -/
theorem twist_boundary (hw : ∀ ⦃x y : G⦄, Joined x y → w x = w y) (n : ℕ) :
    twist w n ∘ₗ boundary G R n = boundary G R n ∘ₗ twist w (n + 1) :=
  linearMap_ext fun c ↦ by
    have hface : ∀ (i : Fin (n + 1)) (t : I), w (SingularCube.face i t c 0) = w (c 0) :=
      fun i t ↦ by
        rw [SingularCube.face_apply]
        exact SingularCube.apply_eq_apply_zero_of_joined w hw c _
    simp only [LinearMap.comp_apply, boundary_ofCube, twist_ofCube, map_smul, map_sum, map_sub,
      hface, Finset.smul_sum, smul_sub, smul_comm (w (c 0))]

/-- **The twist by multiplicative weights is compatible with the push-forward of cross products**:
if `w (f (x, y)) = u x * v y`, the twist by `w` of `f_* (a × b)` is the push-forward of the cross
product of the twists of `a` by `u` and of `b` by `v`, since the origin of a product cube is the
pair of the origins. -/
theorem twist_map_crossProduct {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X × Y, Z)) {w : Z → R} {u : X → R} {v : Y → R}
    (h : ∀ x y, w (f (x, y)) = u x * v y) {p q : ℕ} (a : NormalizedCubicalChain X R p)
    (b : NormalizedCubicalChain Y R q) :
    twist w (p + q) (map R f (p + q) (crossProduct X Y R p q a b)) =
      map R f (p + q) (crossProduct X Y R p q (twist u p a) (twist v q b)) := by
  have key : (crossProduct X Y R p q).compr₂ (twist w (p + q) ∘ₗ map R f (p + q)) =
      ((crossProduct X Y R p q).compl₁₂ (twist u p) (twist v q)).compr₂ (map R f (p + q)) :=
    linearMap_ext fun c ↦ linearMap_ext fun d ↦ by
      have h0 : f (SingularCube.crossProduct c d 0) = f (c 0, d 0) := by
        rw [SingularCube.crossProduct_apply]
        rfl
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        crossProduct_ofCube, map_ofCube, twist_ofCube, map_smul, LinearMap.smul_apply,
        ContinuousMap.comp_apply, h0, h, smul_smul]
      rw [mul_comm (u (c 0))]
  exact LinearMap.congr_fun (LinearMap.congr_fun key a) b

end NormalizedCubicalChain

/-! ### The twist on the direct sum of chains -/

section SumTwist

open NormalizedCubicalChain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **twist** of the direct sum `⨁ n, C^□_n(X; R)` by a weight `w : X → R`, dimension by
dimension: a cube `σ` is scaled by the weight `w (σ 0)` of its origin. -/
def cubicalChainSumTwist (w : X → R) :
    normalizedCubicalChainAlgebra X R →ₗ[R] normalizedCubicalChainAlgebra X R :=
  DirectSum.lmap fun n ↦ NormalizedCubicalChain.twist w n

/-- The twist on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainSumTwist_lof (w : X → R) {n : ℕ} (c : NormalizedCubicalChain X R n) :
    cubicalChainSumTwist w (cubicalChainLof X R n c) =
      cubicalChainLof X R n (NormalizedCubicalChain.twist w n c) :=
  DirectSum.lmap_lof _ n c

/-- The dimension `n` component of a twist is the twist of the component. -/
@[simp]
theorem cubicalChainSumTwist_apply (w : X → R) (a : normalizedCubicalChainAlgebra X R) (n : ℕ) :
    cubicalChainSumTwist w a n = NormalizedCubicalChain.twist w n (a n) :=
  DirectSum.lmap_apply _ a n

/-- **The `0`-chains of a twist**: the coefficient of a point `x` is multiplied by its weight. -/
theorem zeroEquiv_cubicalChainSumTwist_apply_zero (w : X → R)
    (a : normalizedCubicalChainAlgebra X R) (x : X) :
    zeroEquiv X R (cubicalChainSumTwist w a 0) x = w x * zeroEquiv X R (a 0) x := by
  rw [cubicalChainSumTwist_apply, zeroEquiv_twist]

/-- The twist by the constant weight `1` is the identity. -/
@[simp]
theorem cubicalChainSumTwist_one : cubicalChainSumTwist (1 : X → R) = LinearMap.id :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, cubicalChainSumTwist_lof, NormalizedCubicalChain.twist_one]
    rfl

/-- Twisting is multiplicative in the weight. -/
theorem cubicalChainSumTwist_comp (w w' : X → R) :
    cubicalChainSumTwist w ∘ₗ cubicalChainSumTwist w' = cubicalChainSumTwist (w * w') :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cubicalChainSumTwist_lof, cubicalChainSumTwist_lof, cubicalChainSumTwist_lof,
      ← NormalizedCubicalChain.twist_comp, LinearMap.comp_apply]

/-- The twist preserves the cohomological degree. -/
theorem cubicalChainSumTwist_mem (w : X → R) {i : ℤ} {a : normalizedCubicalChainAlgebra X R}
    (ha : a ∈ cubicalChainGrading X R i) :
    cubicalChainSumTwist w a ∈ cubicalChainGrading X R i := by
  rcases (mem_cubicalChainGrading_iff X R).1 ha with rfl | ⟨n, c, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · exact (mem_cubicalChainGrading_iff X R).2
      (Or.inr ⟨n, _, hn, (cubicalChainSumTwist_lof w c).symm⟩)

/-- **The twist by a path-constant weight is a chain map** on the direct sum. -/
theorem cubicalChainDifferential_cubicalChainSumTwist {w : X → R}
    (hw : ∀ ⦃x y : X⦄, Joined x y → w x = w y) (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainDifferential X R (cubicalChainSumTwist w a) =
      cubicalChainSumTwist w (cubicalChainDifferential X R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of n c =>
    rw [← DirectSum.lof_eq_of R, cubicalChainSumTwist_lof]
    cases n with
    | zero => rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero, map_zero]
    | succ k => rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
        cubicalChainSumTwist_lof, ← LinearMap.comp_apply (boundary X R k), ← twist_boundary hw,
        LinearMap.comp_apply]

/-- **The twist is natural in the space**: pushing chains forward along `f` turns the twist by the
weight `w ∘ f` into the twist by `w`. -/
theorem cubicalChainSumMap_cubicalChainSumTwist (f : C(X, Y)) (w : Y → R)
    (a : normalizedCubicalChainAlgebra X R) :
    cubicalChainSumMap R f (cubicalChainSumTwist (w ∘ f) a) =
      cubicalChainSumTwist w (cubicalChainSumMap R f a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of n c => rw [← DirectSum.lof_eq_of R, cubicalChainSumTwist_lof, cubicalChainSumMap_lof,
      cubicalChainSumMap_lof, cubicalChainSumTwist_lof, ← LinearMap.comp_apply (map R f n),
      map_comp_twist, LinearMap.comp_apply]

end SumTwist

section Monoid

variable [Monoid G] [ContinuousMul G] (χ : G →* R)

namespace NormalizedCubicalChain

omit [ContinuousMul G] in
/-- The twist by a character fixes the unit. -/
theorem twist_one_chain : twist χ 0 (one G R) = one G R := by
  rw [one_def, twist_ofCube, SingularCube.point_apply, _root_.map_one, one_smul]

/-- The twist by a character is multiplicative for the Pontryagin product. -/
theorem twist_mul {p q : ℕ} (a : NormalizedCubicalChain G R p)
    (b : NormalizedCubicalChain G R q) :
    twist χ (p + q) (mul G R p q a b) = mul G R p q (twist χ p a) (twist χ q b) := by
  rw [mul_def, mul_def]
  exact twist_map_crossProduct (mulMap G) (fun x y ↦ by rw [mulMap_apply, _root_.map_mul]) a b

end NormalizedCubicalChain

open NormalizedCubicalChain

variable (R) in
/-- The twist of `C^□_*(G; R)` by a character, as an algebra homomorphism, dimension by
dimension. -/
def cubicalChainTwistAlgHom (χ : G →* R) :
    normalizedCubicalChainAlgebra G R →ₐ[R] normalizedCubicalChainAlgebra G R :=
  DirectSum.toAlgebra R _ (fun n ↦ cubicalChainLof G R n ∘ₗ twist χ n)
    (by
      rw [gOne_one, LinearMap.comp_apply, twist_one_chain, DirectSum.lof_eq_of]
      rfl)
    (fun {i j} a b ↦ by
      rw [gMul_mul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        twist_mul, cubicalChainLof_mul])

/-- The twist on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainTwistAlgHom_lof (n : ℕ) (y : NormalizedCubicalChain G R n) :
    cubicalChainTwistAlgHom R χ (cubicalChainLof G R n y) =
      cubicalChainLof G R n (twist χ n y) := by
  rw [DirectSum.lof_eq_of]
  exact DirectSum.toAddMonoid_of _ _ _

/-- The twist by a character is the twist `TauCeti.cubicalChainSumTwist` by its values. -/
theorem cubicalChainTwistAlgHom_apply (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainTwistAlgHom R χ a = cubicalChainSumTwist χ a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of n y => rw [← DirectSum.lof_eq_of R, cubicalChainTwistAlgHom_lof, cubicalChainSumTwist_lof]

/-- The twist preserves the cohomological degree. -/
theorem cubicalChainTwistAlgHom_mem {i : ℤ} {a : normalizedCubicalChainAlgebra G R}
    (ha : a ∈ cubicalChainGrading G R i) :
    cubicalChainTwistAlgHom R χ a ∈ cubicalChainGrading G R i := by
  rw [cubicalChainTwistAlgHom_apply]
  exact cubicalChainSumTwist_mem χ ha

variable {χ}

/-- For a character constant along paths, the twist commutes with the differential. -/
theorem cubicalChainDifferential_cubicalChainTwistAlgHom
    (hχ : ∀ ⦃x y : G⦄, Joined x y → χ x = χ y) (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainDifferential G R (cubicalChainTwistAlgHom R χ a) =
      cubicalChainTwistAlgHom R χ (cubicalChainDifferential G R a) := by
  rw [cubicalChainTwistAlgHom_apply, cubicalChainTwistAlgHom_apply]
  exact cubicalChainDifferential_cubicalChainSumTwist hχ a

variable (R) in
/-- **The twist by a path-constant character is a morphism of DG algebras** of `C^□_*(G; R)`:
on a cube, `σ ↦ χ (σ 0) • σ`.  For the Moore loop space this is the source's `Φ^L`. -/
def cubicalChainTwist (χ : G →* R) (hχ : ∀ ⦃x y : G⦄, Joined x y → χ x = χ y) :
    DGAlgHom (cubicalChain_isDGAlgebra G R) (cubicalChain_isDGAlgebra G R) where
  toAlgHom := cubicalChainTwistAlgHom R χ
  map_mem := cubicalChainTwistAlgHom_mem χ
  map_d' := cubicalChainDifferential_cubicalChainTwistAlgHom hχ

/-- The twist on a chain of dimension `n`. -/
@[simp]
theorem cubicalChainTwist_lof (hχ : ∀ ⦃x y : G⦄, Joined x y → χ x = χ y) (n : ℕ)
    (y : NormalizedCubicalChain G R n) :
    cubicalChainTwist R χ hχ (cubicalChainLof G R n y) = cubicalChainLof G R n (twist χ n y) :=
  cubicalChainTwistAlgHom_lof χ n y

/-- The twist by a path-constant character is the twist `TauCeti.cubicalChainSumTwist` by its
values. -/
theorem cubicalChainTwist_eq_cubicalChainSumTwist (hχ : ∀ ⦃x y : G⦄, Joined x y → χ x = χ y)
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainTwist R χ hχ a = cubicalChainSumTwist χ a :=
  cubicalChainTwistAlgHom_apply χ a

/-- **Twisting is multiplicative in the character.** -/
theorem cubicalChainTwist_mul {ψ : G →* R} (hχ : ∀ ⦃x y : G⦄, Joined x y → χ x = χ y)
    (hψ : ∀ ⦃x y : G⦄, Joined x y → ψ x = ψ y) :
    (cubicalChainTwist R χ hχ).comp (cubicalChainTwist R ψ hψ) =
      cubicalChainTwist R (χ * ψ) fun x y h ↦ by
        rw [mul_apply, mul_apply, hχ h, hψ h] :=
  DGAlgHom.ext fun a ↦ by
    rw [DGAlgHom.comp_apply, cubicalChainTwist_eq_cubicalChainSumTwist,
      cubicalChainTwist_eq_cubicalChainSumTwist, cubicalChainTwist_eq_cubicalChainSumTwist,
      ← LinearMap.comp_apply, cubicalChainSumTwist_comp, FunLike.coe_mul]

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem cubicalChainTwist_one :
    cubicalChainTwist R (1 : G →* R) (fun _ _ _ ↦ rfl) =
      DGAlgHom.id (cubicalChain_isDGAlgebra G R) :=
  DGAlgHom.ext fun a ↦ by
    rw [cubicalChainTwist_eq_cubicalChainSumTwist, FunLike.coe_one, cubicalChainSumTwist_one,
      LinearMap.id_apply, DGAlgHom.id_apply]

/-- **Twisting is natural in the monoid**: the morphism induced by a continuous monoid
homomorphism `φ` turns the twist by `χ ∘ φ` into the twist by `χ`. -/
theorem cubicalChainDGAlgHom_comp_cubicalChainTwist {G' : Type*} [TopologicalSpace G'] [Monoid G']
    [ContinuousMul G'] (φ : G →ₜ* G') {χ : G' →* R}
    (hχ : ∀ ⦃x y : G'⦄, Joined x y → χ x = χ y) :
    (cubicalChainDGAlgHom R φ).comp
        (cubicalChainTwist R (χ.comp φ.toMonoidHom) fun _ _ h ↦ hχ (h.map φ.continuous)) =
      (cubicalChainTwist R χ hχ).comp (cubicalChainDGAlgHom R φ) :=
  DGAlgHom.ext fun a ↦ by
    rw [DGAlgHom.comp_apply, DGAlgHom.comp_apply, cubicalChainDGAlgHom_apply,
      cubicalChainDGAlgHom_apply, cubicalChainTwist_eq_cubicalChainSumTwist,
      cubicalChainTwist_eq_cubicalChainSumTwist]
    exact cubicalChainSumMap_cubicalChainSumTwist φ.toContinuousMap χ a

end Monoid

end TauCeti

end
