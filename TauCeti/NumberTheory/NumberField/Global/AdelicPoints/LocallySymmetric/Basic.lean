/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Arithmetic locally symmetric spaces

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `U` be a subgroup of the finite adelic points `G(𝔸_{K,f})`. Let `E` be a space on which the
rational points `G(K)` act. They act diagonally on `E × G(𝔸_{K,f})/U`, by left multiplication on
the second factor. This file defines the orbit space

`X_U = G(K)\(E × G(𝔸_{K,f})/U)`

with its quotient topology. The class of `(x, a)` is written `[x, a]_U`. Two classes `[x, a]_U` and
`[y, b]_U` agree exactly when `y = γ x` and `b = γ a u` for some `γ ∈ G(K)` and `u ∈ U`.

The case that gives the space its name is that of a connected reductive group `G` over a number
field `K`, a compact open `U`, and the symmetric space `E = G(K_∞)/C A_∞` of `G`. Here
`K_∞ = K ⊗_ℚ ℝ`, `C` is a maximal compact subgroup of `G(K_∞)`, and `A_∞` is the identity component
of the real points of the maximal `ℚ`-split torus in the centre of `Res_{K/ℚ} G`. The group `G(K)`
acts on `E` through the diagonal `G(K) → G(K_∞)`.

The factor `E` is a parameter here, because other spaces are used as well. For the conjugacy class
`X` of a Shimura datum `(G, X)`, `X_U` is the space of analytic points
`TauCeti.Shimura.AnalyticPoints` of the Shimura variety. In general `X` is not the symmetric space
above: for `GL₂` over `ℚ` the symmetric space is the upper half-plane, and the usual `X` is the
union of the upper and the lower half-plane. Only the action of `G(K)` enters. An action of
`G(K_∞)` on `E` gives one of `G(K)` by `MulAction.compHom`.

## Main definitions

* `TauCeti.AdelicPoints.LocallySymmetricSpace E U`: the space `X_U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk U x a`: the class `[x, a]_U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.fiberMap U a`: the map `Γ_a\E → X_U`,
  `[x] ↦ [x, a]_U`, for the arithmetic group `Γ_a = G(K) ∩ a U a⁻¹`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.lift`: the function on `X_U` induced by an invariant
  function of `x` and `a`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap`: the map `X_{U'} → X_U`,
  `[x, a]_{U'} ↦ [x, a]_U`, for `U' ≤ U`.

## Main results

* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_iff`: equality of classes.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_left_iff`: `[x, a]_U = [y, a]_U` exactly
  when `x` and `y` are in one orbit of the arithmetic group `G(K) ∩ a U a⁻¹`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_left_surjective`: if the class set of `U` is a
  point, then `x ↦ [x, a]_U` is surjective.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenEmbedding_fiberMap`: for open `U`, `Γ_a\E` is an
  open subspace of `X_U`. If the class set of `U` is a point, it is all of `X_U`
  (`TauCeti.AdelicPoints.LocallySymmetricSpace.isHomeomorph_fiberMap`).
* `TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenQuotientMap_mk`: the projection
  `E × G(𝔸_{K,f}) → X_U` is an open quotient map.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.continuous_iff_forall_continuous_mk`: for open `U`,
  continuity on `X_U` is continuity in `x` for each fixed `a`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_eq_mk_iff`: the fibres of the level maps.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenQuotientMap_levelMap`: the level maps are open
  quotient maps.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §2.1.1, pp. 909–910.
* J. Newton, J. A. Thorne, *Torsion Galois representations over CM fields and Hecke algebras in the
  derived category*, Forum Math. Sigma 4 (2016), e21, §3.1, pp. 40–41.
-/

public section

open IsDedekindDomain MulAction Topology

namespace TauCeti.AdelicPoints

noncomputable section

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-- **The arithmetic locally symmetric space** `X_U = G(K)\(E × G(𝔸_{K,f})/U)` of the affine group
`G = Spec H` at the level `U`, with archimedean factor `E`: the orbit space of the diagonal action
of the rational points, with the quotient topology. -/
abbrev LocallySymmetricSpace (E : Type*) [MulAction (WithConv (H →ₐ[K] K)) E]
    (U : Subgroup (FiniteAdelicPoints R K H)) : Type _ :=
  BalancedProduct (WithConv (H →ₐ[K] K)) E (FiniteAdelicPoints R K H ⧸ U)

namespace LocallySymmetricSpace

variable {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E]
  {U U' U'' : Subgroup (FiniteAdelicPoints R K H)} {Z : Type*}

/-- The class `[x, a]_U` of a point `x` of `E` and a finite adelic point `a`. -/
def mk (U : Subgroup (FiniteAdelicPoints R K H)) (x : E) (a : FiniteAdelicPoints R K H) :
    LocallySymmetricSpace E U :=
  BalancedProduct.mk (WithConv (H →ₐ[K] K)) x (a : FiniteAdelicPoints R K H ⧸ U)

/-- The class `[x, a]_U` is the class of `(x, a U)` in the balanced product. -/
theorem mk_def (x : E) (a : FiniteAdelicPoints R K H) :
    mk U x a = BalancedProduct.mk (WithConv (H →ₐ[K] K)) x (a : FiniteAdelicPoints R K H ⧸ U) :=
  (rfl)

/-- A property of the points of `X_U` holds once it holds for every class `[x, a]_U`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {motive : LocallySymmetricSpace E U → Prop} (mk : ∀ x a, motive (mk U x a))
    (s : LocallySymmetricSpace E U) : motive s :=
  BalancedProduct.ind (fun x ↦ Quotient.ind (mk x)) s

/-- **Equality of classes.** `[x, a]_U = [y, b]_U` exactly when `y = γ x` and `b = γ a u` for some
`γ ∈ G(K)` and `u ∈ U`. -/
theorem mk_eq_mk_iff {x y : E} {a b : FiniteAdelicPoints R K H} :
    mk U x a = mk U y b ↔ ∃ γ : WithConv (H →ₐ[K] K), ∃ u ∈ U, y = γ • x ∧ b = γ • a * u := by
  rw [mk_def, mk_def, BalancedProduct.mk_coe_eq_mk_coe_iff]

/-- The class is unchanged under right translation of the finite adelic point by the level. -/
theorem mk_mul_of_mem (x : E) (a : FiniteAdelicPoints R K H) {u : FiniteAdelicPoints R K H}
    (hu : u ∈ U) : mk U x (a * u) = mk U x a :=
  (mk_eq_mk_iff.2 ⟨1, u, hu, by simp, by simp⟩).symm

/-- The class is unchanged under the diagonal action of the rational points. -/
@[simp]
theorem mk_smul_smul (γ : WithConv (H →ₐ[K] K)) (x : E) (a : FiniteAdelicPoints R K H) :
    mk U (γ • x) (γ • a) = mk U x a :=
  (mk_eq_mk_iff.2 ⟨γ, 1, one_mem U, rfl, by simp⟩).symm

/-! ### Classes with a fixed finite adelic point -/

/-- The arithmetic group `G(K) ∩ a U a⁻¹` and the stabilizer of the coset `a U` have the same orbits
on `E`. -/
private theorem orbitRel_levelArithmetic_iff (a : FiniteAdelicPoints R K H) (x y : E) :
    orbitRel (levelArithmetic a U) E x y ↔
      orbitRel (stabilizer (WithConv (H →ₐ[K] K)) (a : FiniteAdelicPoints R K H ⧸ U)) E x y := by
  rw [stabilizer_mk]

variable (U) in
/-- The map `Γ_a\E → X_U`, `[x] ↦ [x, a]_U`, for the arithmetic group `Γ_a = G(K) ∩ a U a⁻¹`. -/
def fiberMap (a : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic a U) E → LocallySymmetricSpace E U :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap (a : FiniteAdelicPoints R K H ⧸ U) ∘
    Quotient.congrRight (orbitRel_levelArithmetic_iff a)

/-- The map `Γ_a\E → X_U` sends the orbit of `x` to `[x, a]_U`. -/
@[simp]
theorem fiberMap_mk (a : FiniteAdelicPoints R K H) (x : E) :
    fiberMap U a (Quotient.mk _ x) = mk U x a :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk (a : FiniteAdelicPoints R K H ⧸ U) x

/-- The map `Γ_a\E → X_U` is injective. -/
theorem fiberMap_injective (a : FiniteAdelicPoints R K H) :
    Function.Injective (fiberMap (E := E) U a) :=
  (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective _).comp (Equiv.injective _)

/-- The image of `Γ_a\E` in `X_U` consists of the classes whose second component lies in the orbit
of the coset `a U` under `G(K)`. -/
theorem range_fiberMap (a : FiniteAdelicPoints R K H) :
    Set.range (fiberMap (E := E) U a) = BalancedProduct.orbitProj ⁻¹'
      {Quotient.mk (orbitRel (WithConv (H →ₐ[K] K)) _) (a : FiniteAdelicPoints R K H ⧸ U)} := by
  rw [fiberMap, (Equiv.surjective _).range_comp,
    BalancedProduct.range_orbitRelQuotientStabilizerMap]

/-- When the class set of `U` is a point, the map `Γ_a\E → X_U` is surjective. -/
theorem fiberMap_surjective [Subsingleton (ClassSet U)] (a : FiniteAdelicPoints R K H) :
    Function.Surjective (fiberMap (E := E) U a) := by
  have : IsPretransitive (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U) :=
    (pretransitive_iff_subsingleton_quotient _ _).2
      (doubleCosetEquivOrbitRelQuotient U).symm.subsingleton
  exact (TauCeti.MulAction.orbitRelQuotientStabilizerMap_surjective _).comp (Equiv.surjective _)

/-- For a fixed finite adelic point `a`, the classes `[x, a]_U` and `[y, a]_U` agree exactly when
`x` and `y` are in the same orbit of the arithmetic group `G(K) ∩ a U a⁻¹`. -/
theorem mk_eq_mk_left_iff {x y : E} {a : FiniteAdelicPoints R K H} :
    mk U x a = mk U y a ↔ ∃ γ ∈ levelArithmetic a U, y = γ • x := by
  rw [eq_comm, ← fiberMap_mk, ← fiberMap_mk, (fiberMap_injective a).eq_iff, Quotient.eq,
    orbitRel_apply, mem_orbit_iff]
  simp only [Subtype.exists, Subgroup.mk_smul, exists_prop, eq_comm]

/-- When the class set of `U` is a point, every class is of the form `[x, a]_U` for a fixed finite
adelic point `a`, for instance `a = 1`. -/
theorem mk_left_surjective [Subsingleton (ClassSet U)] (a : FiniteAdelicPoints R K H) :
    Function.Surjective fun x : E ↦ mk U x a := by
  simpa only [Function.comp_def, fiberMap_mk] using
    (fiberMap_surjective (E := E) a).comp Quotient.mk_surjective

/-- When `E` is a point and the class set of `U` is a point, `X_U` is a point. -/
theorem subsingleton_of_subsingleton_classSet [Subsingleton E] [Subsingleton (ClassSet U)] :
    Subsingleton (LocallySymmetricSpace E U) :=
  (mk_left_surjective 1).subsingleton

/-! ### Functions on the locally symmetric space -/

/-- A function of `x ∈ E` and `a ∈ G(𝔸_{K,f})` that is invariant under the diagonal action of `G(K)`
and under right translation by `U` descends to `X_U`. -/
def lift (f : E → FiniteAdelicPoints R K H → Z)
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) (x : E) (a : FiniteAdelicPoints R K H), ∀ u ∈ U,
      f (γ • x) (γ • a * u) = f x a) : LocallySymmetricSpace E U → Z :=
  Quotient.lift
    (fun p : E × FiniteAdelicPoints R K H ⧸ U ↦ Quotient.liftOn' p.2 (f p.1) fun a b h ↦ by
      simpa using (hf 1 p.1 a _ (QuotientGroup.leftRel_apply.1 h)).symm)
    fun ⟨x, a⟩ ⟨y, b⟩ h ↦ by
      induction a using QuotientGroup.induction_on with | _ a
      induction b using QuotientGroup.induction_on with | _ b
      obtain ⟨γ, u, hu, rfl, rfl⟩ := mk_eq_mk_iff.1 (Quotient.sound h)
      exact (hf γ x a u hu).symm

/-- The descended function has value `f x a` at `[x, a]_U`. -/
@[simp]
theorem lift_mk (f : E → FiniteAdelicPoints R K H → Z)
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) (x : E) (a : FiniteAdelicPoints R K H), ∀ u ∈ U,
      f (γ • x) (γ • a * u) = f x a) (x : E) (a : FiniteAdelicPoints R K H) :
    lift f hf (mk U x a) = f x a :=
  (rfl)

/-- Functions on `X_U` agree when they agree on every class `[x, a]_U`. -/
@[ext]
protected theorem funext {f g : LocallySymmetricSpace E U → Z}
    (h : ∀ x a, f (mk U x a) = g (mk U x a)) : f = g :=
  funext (ind h)

/-- **Descent of invariant functions.** An invariant function of `x` and `a` comes from exactly one
function on `X_U`. -/
theorem existsUnique_forall_mk_eq (f : E → FiniteAdelicPoints R K H → Z)
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) (x : E) (a : FiniteAdelicPoints R K H), ∀ u ∈ U,
      f (γ • x) (γ • a * u) = f x a) :
    ∃! F : LocallySymmetricSpace E U → Z, ∀ x a, F (mk U x a) = f x a :=
  ⟨lift f hf, lift_mk f hf, fun _ hF ↦
    LocallySymmetricSpace.funext fun x a ↦ (hF x a).trans (lift_mk f hf x a).symm⟩

/-! ### The topology -/

section Topology

variable [TopologicalSpace E]

/-- The class `[x, a]_U` depends continuously on `x` and `a`. -/
@[fun_prop]
theorem continuous_mk {Y : Type*} [TopologicalSpace Y] {x : Y → E}
    {a : Y → FiniteAdelicPoints R K H} (hx : Continuous x) (ha : Continuous a) :
    Continuous fun y ↦ mk U (x y) (a y) :=
  continuous_quotient_mk'.comp (hx.prodMk (QuotientGroup.continuous_mk.comp ha))

variable (E U) in
/-- The projection `E × G(𝔸_{K,f}) → X_U`, `(x, a) ↦ [x, a]_U`, is a quotient map. It is open when
`G(K)` acts on `E` by homeomorphisms
(`TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenQuotientMap_mk`). -/
theorem isQuotientMap_mk :
    IsQuotientMap fun p : E × FiniteAdelicPoints R K H ↦ mk U p.1 p.2 :=
  isQuotientMap_quotient_mk'.comp
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap

/-- A map from `X_U` is continuous exactly when it is so as a function of `x` and `a`. -/
theorem continuous_iff [TopologicalSpace Z] {f : LocallySymmetricSpace E U → Z} :
    Continuous f ↔ Continuous fun p : E × FiniteAdelicPoints R K H ↦ f (mk U p.1 p.2) :=
  (isQuotientMap_mk E U).continuous_iff

/-- For an open level `U`, a map from `X_U` is continuous exactly when `x ↦ f [x, a]_U` is
continuous for each `a`. -/
theorem continuous_iff_forall_continuous_mk [TopologicalSpace Z]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) {f : LocallySymmetricSpace E U → Z} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ f (mk U x a) := by
  have := QuotientGroup.discreteTopology hU
  rw [isQuotientMap_quotient_mk'.continuous_iff, continuous_prod_of_discrete_right]
  exact QuotientGroup.mk_surjective.forall

variable [ContinuousConstSMul (WithConv (H →ₐ[K] K)) E]

variable (E U) in
/-- The projection `E × G(𝔸_{K,f}) → X_U`, `(x, a) ↦ [x, a]_U`, is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun p : E × FiniteAdelicPoints R K H ↦ mk U p.1 p.2 :=
  MulAction.isOpenQuotientMap_quotientMk.comp
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk)

/-- For an open level `U`, the orbit space `Γ_a\E` is an open subspace of `X_U`. -/
theorem isOpenEmbedding_fiberMap (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : FiniteAdelicPoints R K H) : IsOpenEmbedding (fiberMap (E := E) U a) :=
  have := QuotientGroup.discreteTopology hU
  (BalancedProduct.isOpenEmbedding_orbitRelQuotientStabilizerMap _).comp
    (Homeomorph.Quotient.congrRight (orbitRel_levelArithmetic_iff a)).isOpenEmbedding

/-- For an open level `U` whose class set is a point, `Γ_a\E → X_U`, `[x] ↦ [x, a]_U`, is a
homeomorphism. -/
theorem isHomeomorph_fiberMap [Subsingleton (ClassSet U)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (a : FiniteAdelicPoints R K H) :
    IsHomeomorph (fiberMap (E := E) U a) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨(isOpenEmbedding_fiberMap hU a).isEmbedding, fiberMap_surjective a⟩

/-- For an open level `U` and a fixed finite adelic point `a`, the map `E → X_U`, `x ↦ [x, a]_U`, is
open. By `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_left_iff` its fibres are the orbits
of the arithmetic group `G(K) ∩ a U a⁻¹`. -/
theorem isOpenMap_mk_left (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : FiniteAdelicPoints R K H) : IsOpenMap fun x : E ↦ mk U x a := by
  have : ContinuousConstSMul (levelArithmetic a U) E :=
    ⟨fun γ ↦ continuous_const_smul (γ : WithConv (H →ₐ[K] K))⟩
  simpa only [Function.comp_def, fiberMap_mk] using
    (isOpenEmbedding_fiberMap (E := E) hU a).isOpenMap.comp isOpenQuotientMap_quotientMk.isOpenMap

end Topology

/-! ### Level maps -/

/-- **The level map** `X_{U'} → X_U`, `[x, a]_{U'} ↦ [x, a]_U`, for levels `U' ≤ U`. -/
def levelMap (h : U' ≤ U) : LocallySymmetricSpace E U' → LocallySymmetricSpace E U :=
  BalancedProduct.mapRight (Subgroup.quotientMapOfLE h) (Subgroup.quotientMapOfLE_smul h)

/-- The level map is the map of balanced products induced by `G(𝔸_{K,f})/U' → G(𝔸_{K,f})/U`. -/
theorem levelMap_def (h : U' ≤ U) (s : LocallySymmetricSpace E U') :
    levelMap h s = BalancedProduct.mapRight (Subgroup.quotientMapOfLE h)
      (Subgroup.quotientMapOfLE_smul h) s :=
  (rfl)

/-- The level map sends `[x, a]_{U'}` to `[x, a]_U`. -/
@[simp]
theorem levelMap_mk (h : U' ≤ U) (x : E) (a : FiniteAdelicPoints R K H) :
    levelMap h (mk U' x a) = mk U x a :=
  BalancedProduct.mapRight_mk _ _ x (a : FiniteAdelicPoints R K H ⧸ U')

/-- The level map from a level to itself is the identity. -/
@[simp]
theorem levelMap_refl : levelMap (E := E) (le_refl U) = id := by
  ext x a
  simp

/-- Level maps compose along inclusions of levels. -/
@[simp]
theorem levelMap_levelMap (h : U'' ≤ U') (h' : U' ≤ U) (s : LocallySymmetricSpace E U'') :
    levelMap h' (levelMap h s) = levelMap (h.trans h') s := by
  cases s
  simp

/-- The level maps compose. -/
theorem levelMap_comp_levelMap (h : U'' ≤ U') (h' : U' ≤ U) :
    levelMap h' ∘ levelMap h = levelMap (E := E) (h.trans h') :=
  funext (levelMap_levelMap h h')

/-- The fibre of the level map over `[x, a]_U` consists of the classes `[x, a u]_{U'}` for
`u ∈ U`. -/
theorem levelMap_eq_mk_iff (h : U' ≤ U) {s : LocallySymmetricSpace E U'} {x : E}
    {a : FiniteAdelicPoints R K H} : levelMap h s = mk U x a ↔ ∃ u ∈ U, mk U' x (a * u) = s := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · cases s with | _ y b
    rw [levelMap_mk, eq_comm, mk_eq_mk_iff] at hs
    obtain ⟨γ, u, hu, rfl, rfl⟩ := hs
    exact ⟨u, hu, by rw [← mk_smul_smul γ, rational_smul_def, rational_smul_def, mul_assoc]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [levelMap_mk, mk_mul_of_mem x a hu]

/-- Let `U' ≤ U` and let `b = γ a u` with `γ ∈ G(K)` and `u ∈ U`. The level map carries the piece
`Γ_{b,U'}\E` to the piece `Γ_{a,U}\E` by `[x] ↦ [γ⁻¹ x]`. -/
theorem levelMap_fiberMap_smul_mul (h : U' ≤ U) (γ : WithConv (H →ₐ[K] K))
    (a : FiniteAdelicPoints R K H) {u : FiniteAdelicPoints R K H} (hu : u ∈ U) (x : E) :
    levelMap h (fiberMap U' (γ • a * u) (Quotient.mk _ x)) =
      fiberMap U a (Quotient.mk _ (γ⁻¹ • x)) := by
  rw [fiberMap_mk, fiberMap_mk, levelMap_mk, mk_mul_of_mem _ _ hu, ← mk_smul_smul γ (γ⁻¹ • x) a,
    smul_inv_smul]

/-- The level maps are continuous. -/
@[fun_prop]
theorem continuous_levelMap [TopologicalSpace E] (h : U' ≤ U) :
    Continuous (levelMap (E := E) h) :=
  continuous_iff.2 <| by
    simpa only [levelMap_mk] using continuous_mk continuous_fst continuous_snd

/-- The level maps are open quotient maps; in particular they are surjective. -/
theorem isOpenQuotientMap_levelMap [TopologicalSpace E] (h : U' ≤ U) :
    IsOpenQuotientMap (levelMap (E := E) h) where
  surjective s := by
    cases s with | _ x a
    exact ⟨mk U' x a, levelMap_mk h x a⟩
  continuous := continuous_levelMap h
  isOpenMap V hV := by
    -- The inverse image of the image of `V` in `E × G(𝔸_{K,f})` is the union over `u ∈ U` of the
    -- sets of the `(x, a)` with `[x, a u]_{U'} ∈ V`.
    have key : (fun p : E × FiniteAdelicPoints R K H ↦ mk U p.1 p.2) ⁻¹' (levelMap h '' V) =
        ⋃ u ∈ U, (fun p : E × FiniteAdelicPoints R K H ↦ mk U' p.1 (p.2 * u)) ⁻¹' V := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, levelMap_eq_mk_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, hs, u, hu, h⟩ ↦ ⟨u, hu, h ▸ hs⟩, fun ⟨u, hu, hs⟩ ↦ ⟨_, hs, u, hu, rfl⟩⟩
    rw [← (isQuotientMap_mk E U).isOpen_preimage, key]
    exact isOpen_biUnion fun u _ ↦
      hV.preimage (continuous_mk continuous_fst (continuous_snd.mul_const u))

end LocallySymmetricSpace

end

end TauCeti.AdelicPoints
