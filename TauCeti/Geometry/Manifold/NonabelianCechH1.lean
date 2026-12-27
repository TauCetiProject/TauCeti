/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Nonabelian Čech `H¹` of a cover with coefficients in a Lie group

Let `G` be a `C^n` Lie group modelled on `IG` and let `U : ι → Set B` be a family of subsets of a
manifold `B` modelled on `IB`. A family `c i j : B → G` is a `C^n` cocycle on `U`
(`TauCeti.IsContMDiffGroupCocycle`) when `c j k * c i j = c i k` on the triple overlaps and each
`c i j` is `C^n` on `U i ∩ U j`; this is the convention of `TauCeti.fiberBundleCoreOfGroupCocycle`,
in which `c i j` carries fibre coordinates of chart `i` to fibre coordinates of chart `j`. Two
families are `C^n`-cohomologous (`TauCeti.IsContMDiffCohomologous`) when
`c' i j = (h j)⁻¹ * c i j * h i` on the overlaps for a `0`-cochain `h` with each `h i` of class
`C^n` on `U i`. In terms of local sections `s i` of a principal bundle with `s j = s i • g i j`,
where `g i j = c j i`, this is the change of transition functions under `s i ↦ s i • h i`.

The **nonabelian Čech `H¹`** of the cover, `TauCeti.NonabelianCechH1 IB IG n G U`, is the set of
`C^n` cocycles modulo this equivalence relation. It is a pointed set, with base point the class of
the constant cocycle `1`, and a class is the base point exactly when its cocycles are coboundaries
`(h j)⁻¹ * h i` (`TauCeti.NonabelianCechH1.mk_eq_one_iff`). A refinement `V k ⊆ U (τ k)` induces
the refinement map `TauCeti.NonabelianCechH1.refine τ`, which restricts cocycles along `τ`. It
preserves the base point, is functorial for the identity and for composite refinements, and does
not depend on the choice of `τ` (`TauCeti.NonabelianCechH1.refine_eq_refine`), because two choices
differ by the coboundary of the transitions `c (τ' k) (τ k)` between the chosen charts.

A `C^n` group homomorphism `ρ : G →* H` pushes cocycles and cohomologous pairs forward pointwise,
inducing the pointed map `TauCeti.NonabelianCechH1.map ρ`, which is functorial under identity and
composition and commutes with cover refinement. A `C^n` map `f : B' → B` pulls cocycles on `U`
back to cocycles `c ∘ f` on the inverse-image cover `f⁻¹(U i)`, inducing the pointed map
`TauCeti.NonabelianCechH1.comap`, which is functorial and commutes with cover refinement and with
pushforward.

For a commutative Lie group `A`, pointwise products and inverses of `C^n` cocycles are `C^n`
cocycles, compatibly with being cohomologous, so the nonabelian Čech `H¹` is a commutative group
(`TauCeti.NonabelianCechH1.instCommGroup`) with unit the base point. The product is the class of
the tensor product of two principal `A`-bundles trivialized over the cover, and the inverse, the
pushforward along `a ↦ a⁻¹` (`TauCeti.NonabelianCechH1.map_invMonoidHom`), is the class of the dual
bundle. Refinement maps are group homomorphisms (`TauCeti.NonabelianCechH1.refine_mul`,
`TauCeti.NonabelianCechH1.refine_inv`), and so are pullbacks along `C^n` maps
(`TauCeti.NonabelianCechH1.comap_mul`, `TauCeti.NonabelianCechH1.comap_inv`) and pushforwards along
`C^n` homomorphisms of commutative Lie groups (`TauCeti.NonabelianCechH1.map_mul`,
`TauCeti.NonabelianCechH1.map_inv`).

Mathlib's `CategoryTheory.PresheafOfGroups.H1` is the corresponding set for a presheaf of groups on
a category, whose `1`-cochains are compatible families of sections over every object mapping to
two members of the cover. Here cochains are functions `B → G` on a cover by arbitrary subsets,
`C^n` for any `n`, which is the form in which `TauCeti.fiberBundleCoreOfGroupCocycle` and
`TauCeti.diffeomorphOfCohomologous` consume them.

The classification of principal bundles by this set is in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Classification`.

## Main definitions

* `TauCeti.IsContMDiffGroupCocycle`: `C^n` group-valued cocycles on a cover.
* `TauCeti.IsContMDiffCohomologous`: cocycles differing by a `C^n` `0`-cochain.
* `TauCeti.NonabelianCechH1`: the nonabelian Čech `H¹` of a cover, with
  `TauCeti.NonabelianCechH1.refine` its refinement maps, `TauCeti.NonabelianCechH1.map` its
  pushforward along `C^n` group homomorphisms, `TauCeti.NonabelianCechH1.comap` its pullback
  along `C^n` maps, `TauCeti.NonabelianCechH1.ofLE` the map which forgets regularity, and
  `TauCeti.NonabelianCechH1.lift` descending cohomology-invariant functions of cocycles to it.
* `TauCeti.NonabelianCechH1.instCommGroup`: for a commutative Lie group, the group of classes
  under the pointwise product of cocycles (`TauCeti.NonabelianCechH1.mk_mul`,
  `TauCeti.NonabelianCechH1.mk_inv`).

## References

* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer, 1966, §3.1 (the nonabelian
  first Čech cohomology set of a covering, its refinement maps, and its functoriality under group
  homomorphisms).
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {ι κ ν B G : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]

/-! ### Cocycles and cohomologous cocycles -/

variable (IB IG n) in
/-- A family `c i j : B → G` is a `C^n` cocycle on the cover `U` when it satisfies the cocycle
condition `c j k b * c i j b = c i k b` on the triple overlaps and each `c i j` is `C^n` on the
overlap `U i ∩ U j`. This is the composition convention of
`TauCeti.fiberBundleCoreOfGroupCocycle`: `c i j` carries fibre coordinates of chart `i` to fibre
coordinates of chart `j`. The values of `c i j` off `U i ∩ U j` are irrelevant. -/
structure IsContMDiffGroupCocycle (U : ι → Set B) (c : ι → ι → B → G) : Prop where
  mul_eq : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b
  contMDiffOn : ∀ i j, ContMDiffOn IB IG n (c i j) (U i ∩ U j)

variable (IB IG n) in
/-- Two families `c c' : ι → ι → B → G` are `C^n`-cohomologous on the cover `U` when
`c' i j = (h j)⁻¹ * c i j * h i` on every overlap `U i ∩ U j`, for some `0`-cochain `h` with each
`h i` of class `C^n` on `U i`. This is how the transition functions change when the local sections
of chart `i` are multiplied by `h i`. -/
def IsContMDiffCohomologous (U : ι → Set B) (c c' : ι → ι → B → G) : Prop :=
  ∃ h : ι → B → G, (∀ i, ContMDiffOn IB IG n (h i) (U i)) ∧
    ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b

/-- Unfolding `TauCeti.IsContMDiffCohomologous`: the families are related by a `C^n` `0`-cochain. -/
theorem isContMDiffCohomologous_iff {U : ι → Set B} {c c' : ι → ι → B → G} :
    IsContMDiffCohomologous IB IG n U c c' ↔ ∃ h : ι → B → G,
      (∀ i, ContMDiffOn IB IG n (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b :=
  Iff.rfl

namespace IsContMDiffGroupCocycle

variable {U : ι → Set B} {c : ι → ι → B → G}

/-- The constant cocycle `1`. -/
theorem one : IsContMDiffGroupCocycle IB IG n U fun _ _ _ ↦ (1 : G) :=
  ⟨fun _ _ _ _ _ ↦ mul_one 1, fun _ _ ↦ contMDiffOn_const⟩

/-- The `C^n` cocycle `c` is continuous on the overlaps. -/
theorem continuousOn (hc : IsContMDiffGroupCocycle IB IG n U c) (i j : ι) :
    ContinuousOn (c i j) (U i ∩ U j) :=
  (hc.contMDiffOn i j).continuousOn

/-- A `C^n` cocycle is a `C^m` cocycle for `m ≤ n`. -/
theorem of_le (hc : IsContMDiffGroupCocycle IB IG n U c) {m : ℕ∞ω} (hmn : m ≤ n) :
    IsContMDiffGroupCocycle IB IG m U c :=
  ⟨hc.mul_eq, fun i j ↦ (hc.contMDiffOn i j).of_le hmn⟩

/-- On a triple overlap, `c i j` is the transition from `i` to `j` through a third chart `a`. -/
theorem eq_mul_inv (hc : IsContMDiffGroupCocycle IB IG n U c) {a i j : ι} {b : B}
    (hb : b ∈ U a ∩ U i ∩ U j) : c i j b = c a j b * (c a i b)⁻¹ :=
  eq_mul_inv_of_mul_eq (hc.mul_eq a i j b hb)

/-- Restricting a cocycle along a refinement `V k ⊆ U (τ k)` gives a cocycle on `V`. -/
theorem comp (hc : IsContMDiffGroupCocycle IB IG n U c) {V : κ → Set B} (τ : κ → ι)
    (hτ : ∀ k, V k ⊆ U (τ k)) :
    IsContMDiffGroupCocycle IB IG n V fun k l ↦ c (τ k) (τ l) where
  mul_eq k l m b hb := hc.mul_eq _ _ _ b ⟨⟨hτ k hb.1.1, hτ l hb.1.2⟩, hτ m hb.2⟩
  contMDiffOn k l := (hc.contMDiffOn _ _).mono (inter_subset_inter (hτ k) (hτ l))

end IsContMDiffGroupCocycle

namespace IsContMDiffCohomologous

variable {U : ι → Set B} {c c' c'' : ι → ι → B → G}

/-- Families that agree on every overlap are cohomologous, through the constant cochain `1`. -/
theorem of_eqOn (h : ∀ i j, EqOn (c i j) (c' i j) (U i ∩ U j)) :
    IsContMDiffCohomologous IB IG n U c c' :=
  ⟨fun _ _ ↦ 1, fun _ ↦ contMDiffOn_const, fun i j b hb ↦ by simp [h i j hb]⟩

/-- `C^n`-cohomologous families are `C^m`-cohomologous for `m ≤ n`. -/
theorem of_le (h : IsContMDiffCohomologous IB IG n U c c') {m : ℕ∞ω} (hmn : m ≤ n) :
    IsContMDiffCohomologous IB IG m U c c' := by
  obtain ⟨h, hh, hcc'⟩ := h
  exact ⟨h, fun i ↦ (hh i).of_le hmn, hcc'⟩

/-- Every family is cohomologous to itself. -/
@[refl]
theorem refl (c : ι → ι → B → G) : IsContMDiffCohomologous IB IG n U c c :=
  of_eqOn fun _ _ ↦ eqOn_refl _ _

/-- Being cohomologous is symmetric, through the inverse cochain. -/
theorem symm [LieGroup IG n G] (h : IsContMDiffCohomologous IB IG n U c c') :
    IsContMDiffCohomologous IB IG n U c' c := by
  obtain ⟨h, hh, hcc'⟩ := h
  refine ⟨fun i b ↦ (h i b)⁻¹, fun i ↦ (hh i).inv, fun i j b hb ↦ ?_⟩
  simp [hcc' i j b hb, mul_assoc]

/-- Being cohomologous is transitive, through the product of the cochains. -/
theorem trans [LieGroup IG n G] (h : IsContMDiffCohomologous IB IG n U c c')
    (h' : IsContMDiffCohomologous IB IG n U c' c'') :
    IsContMDiffCohomologous IB IG n U c c'' := by
  obtain ⟨h, hh, hcc'⟩ := h
  obtain ⟨h', hh', hc'c''⟩ := h'
  refine ⟨fun i b ↦ h i b * h' i b, fun i ↦ (hh i).mul (hh' i), fun i j b hb ↦ ?_⟩
  simp [hc'c'' i j b hb, hcc' i j b hb, mul_assoc]

/-- Restricting cohomologous families along a refinement `V k ⊆ U (τ k)` gives cohomologous
families on `V`, through the restricted cochain `h ∘ τ`. -/
theorem comp (h : IsContMDiffCohomologous IB IG n U c c') {V : κ → Set B} (τ : κ → ι)
    (hτ : ∀ k, V k ⊆ U (τ k)) :
    IsContMDiffCohomologous IB IG n V (fun k l ↦ c (τ k) (τ l)) fun k l ↦ c' (τ k) (τ l) := by
  obtain ⟨h, hh, hcc'⟩ := h
  exact ⟨fun k ↦ h (τ k), fun k ↦ (hh (τ k)).mono (hτ k), fun k l b hb ↦
    hcc' _ _ b ⟨hτ k hb.1, hτ l hb.2⟩⟩

end IsContMDiffCohomologous

/-- Two refinement maps `τ τ' : κ → ι` of `V` into `U` restrict a cocycle to cohomologous
cocycles on `V`, through the cochain `k ↦ c (τ' k) (τ k)` of transitions between the two chosen
charts. -/
theorem IsContMDiffGroupCocycle.isContMDiffCohomologous_comp {U : ι → Set B} {c : ι → ι → B → G}
    (hc : IsContMDiffGroupCocycle IB IG n U c)
    {V : κ → Set B} (τ τ' : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (hτ' : ∀ k, V k ⊆ U (τ' k)) :
    IsContMDiffCohomologous IB IG n V (fun k l ↦ c (τ k) (τ l)) fun k l ↦ c (τ' k) (τ' l) := by
  refine ⟨fun k ↦ c (τ' k) (τ k), fun k ↦ (hc.contMDiffOn _ _).mono fun b hb ↦
    ⟨hτ' k hb, hτ k hb⟩, fun k l b hb ↦ ?_⟩
  have hk := hτ k hb.1
  have hk' := hτ' k hb.1
  have hl := hτ l hb.2
  have hl' := hτ' l hb.2
  rw [mul_assoc, hc.mul_eq _ _ _ b ⟨⟨hk', hk⟩, hl⟩]
  exact eq_inv_mul_of_mul_eq (hc.mul_eq _ _ _ b ⟨⟨hk', hl'⟩, hl⟩)

/-! ### Nonabelian Čech `H¹` -/

variable (IB IG n G) in
/-- The relation of being `C^n`-cohomologous, on the `C^n` cocycles of the cover `U`. -/
def contMDiffCohomologousSetoid [LieGroup IG n G] (U : ι → Set B) :
    Setoid {c : ι → ι → B → G // IsContMDiffGroupCocycle IB IG n U c} where
  r c c' := IsContMDiffCohomologous IB IG n U c.val c'.val
  iseqv := ⟨fun c ↦ .refl c.val, .symm, .trans⟩

variable (IB IG n G) in
/-- The **nonabelian Čech `H¹`** of the cover `U` with coefficients in the `C^n` functions to the
Lie group `G`: the `C^n` cocycles of `U` modulo the relation of being `C^n`-cohomologous. It is a
pointed set, with base point the class of the constant cocycle `1`
(`TauCeti.NonabelianCechH1.instOne`). -/
def NonabelianCechH1 [LieGroup IG n G] (U : ι → Set B) : Type _ :=
  Quotient (contMDiffCohomologousSetoid IB IG n G U)

namespace NonabelianCechH1

variable [LieGroup IG n G] {U : ι → Set B} {V : κ → Set B} {W : ν → Set B}

/-- The class of a `C^n` cocycle in the nonabelian Čech `H¹`. -/
def mk (c : ι → ι → B → G) (hc : IsContMDiffGroupCocycle IB IG n U c) :
    NonabelianCechH1 IB IG n G U :=
  Quotient.mk _ ⟨c, hc⟩

/-- Two cocycles have the same class exactly when they are cohomologous. -/
theorem mk_eq_mk_iff {c c' : ι → ι → B → G} {hc : IsContMDiffGroupCocycle IB IG n U c}
    {hc' : IsContMDiffGroupCocycle IB IG n U c'} :
    mk c hc = mk c' hc' ↔ IsContMDiffCohomologous IB IG n U c c' :=
  Quotient.eq

/-- Every class is the class of a cocycle. -/
@[elab_as_elim]
theorem ind {motive : NonabelianCechH1 IB IG n G U → Prop}
    (mk : ∀ c hc, motive (mk c hc)) (x : NonabelianCechH1 IB IG n G U) : motive x :=
  Quotient.ind (fun c ↦ mk c.val c.property) x

/-- Descend a function of `C^n` cocycles which is invariant under being `C^n`-cohomologous to a
function on the nonabelian Čech `H¹`. -/
def lift {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContMDiffGroupCocycle IB IG n U c → α)
    (hf : ∀ c c' hc hc', IsContMDiffCohomologous IB IG n U c c' → f c hc = f c' hc') :
    NonabelianCechH1 IB IG n G U → α :=
  Quotient.lift (fun c ↦ f c.val c.property) fun c c' ↦ hf c.val c'.val c.property c'.property

@[simp]
theorem lift_mk {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContMDiffGroupCocycle IB IG n U c → α)
    (hf : ∀ c c' hc hc', IsContMDiffCohomologous IB IG n U c c' → f c hc = f c' hc')
    (c : ι → ι → B → G) (hc : IsContMDiffGroupCocycle IB IG n U c) :
    lift f hf (mk c hc) = f c hc :=
  (rfl)

/-- `TauCeti.NonabelianCechH1.lift f hf` is the unique function on classes which is `f` on the
class of every cocycle. -/
theorem lift_unique {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContMDiffGroupCocycle IB IG n U c → α)
    (hf : ∀ c c' hc hc', IsContMDiffCohomologous IB IG n U c c' → f c hc = f c' hc')
    (g : NonabelianCechH1 IB IG n G U → α) (hg : ∀ c hc, g (mk c hc) = f c hc) :
    g = lift f hf :=
  funext <| ind hg

/-- The base point of the nonabelian Čech `H¹`: the class of the constant cocycle `1`. -/
instance instOne : One (NonabelianCechH1 IB IG n G U) :=
  ⟨mk (fun _ _ _ ↦ 1) .one⟩

/-- The base point is the class of the constant cocycle `1`. -/
theorem one_def : (1 : NonabelianCechH1 IB IG n G U) = mk (fun _ _ _ ↦ 1) .one :=
  (rfl)

/-- A cocycle has trivial class exactly when it is a coboundary: `c i j = (h j)⁻¹ * h i` on the
overlaps for a `C^n` `0`-cochain `h`. -/
theorem mk_eq_one_iff {c : ι → ι → B → G} {hc : IsContMDiffGroupCocycle IB IG n U c} :
    mk c hc = 1 ↔ ∃ h : ι → B → G, (∀ i, ContMDiffOn IB IG n (h i) (U i)) ∧
      ∀ i j b, b ∈ U i ∩ U j → c i j b = (h j b)⁻¹ * h i b := by
  rw [one_def, mk_eq_mk_iff]
  constructor
  · intro hcoh
    obtain ⟨h, hh, h1c⟩ := hcoh.symm
    exact ⟨h, hh, fun i j b hb ↦ by simpa using h1c i j b hb⟩
  · rintro ⟨h, hh, hch⟩
    exact IsContMDiffCohomologous.symm ⟨h, hh, fun i j b hb ↦ by simpa using hch i j b hb⟩

/-- The map from the nonabelian Čech `H¹` of `C^n` cocycles to that of `C^m` cocycles for `m ≤ n`,
which forgets regularity: it sends the class of a `C^n` cocycle to the class of the same cocycle. -/
def ofLE {m : ℕ∞ω} [LieGroup IG m G] (hmn : m ≤ n) :
    NonabelianCechH1 IB IG n G U → NonabelianCechH1 IB IG m G U :=
  lift (fun c hc ↦ mk c (hc.of_le hmn)) fun _ _ _ _ h ↦ mk_eq_mk_iff.2 (h.of_le hmn)

@[simp]
theorem ofLE_mk {m : ℕ∞ω} [LieGroup IG m G] (hmn : m ≤ n) (c : ι → ι → B → G)
    (hc : IsContMDiffGroupCocycle IB IG n U c) : ofLE hmn (mk c hc) = mk c (hc.of_le hmn) :=
  (rfl)

/-- Forgetting regularity preserves the base point. -/
@[simp]
theorem ofLE_one {m : ℕ∞ω} [LieGroup IG m G] (hmn : m ≤ n) :
    ofLE hmn (1 : NonabelianCechH1 IB IG n G U) = 1 :=
  (rfl)

/-- Keeping the regularity is the identity. -/
@[simp]
theorem ofLE_rfl (x : NonabelianCechH1 IB IG n G U) : ofLE le_rfl x = x :=
  ind (fun _ _ ↦ rfl) x

/-- Forgetting regularity in two steps is forgetting it at once. -/
@[simp]
theorem ofLE_ofLE {l m : ℕ∞ω} [LieGroup IG l G] [LieGroup IG m G] (hlm : l ≤ m) (hmn : m ≤ n)
    (x : NonabelianCechH1 IB IG n G U) : ofLE hlm (ofLE hmn x) = ofLE (hlm.trans hmn) x :=
  ind (fun _ _ ↦ rfl) x

/-- The **refinement map** of nonabelian Čech `H¹` along a refinement `V k ⊆ U (τ k)`: it restricts
a cocycle `c` on `U` to the cocycle `(k, l) ↦ c (τ k) (τ l)` on `V`. By
`TauCeti.NonabelianCechH1.refine_eq_refine` it does not depend on the choice of `τ`. -/
def refine (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) :
    NonabelianCechH1 IB IG n G U → NonabelianCechH1 IB IG n G V :=
  Quotient.map (fun c ↦ ⟨fun k l ↦ c.val (τ k) (τ l), c.property.comp τ hτ⟩) fun _ _ h ↦ h.comp τ hτ

@[simp]
theorem refine_mk (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (c : ι → ι → B → G)
    (hc : IsContMDiffGroupCocycle IB IG n U c) :
    refine τ hτ (mk c hc) = mk (fun k l ↦ c (τ k) (τ l)) (hc.comp τ hτ) :=
  (rfl)

/-- Refinement maps preserve the base point. -/
@[simp]
theorem refine_one (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) :
    refine τ hτ (1 : NonabelianCechH1 IB IG n G U) = 1 :=
  (rfl)

/-- The refinement map along the identity of a cover is the identity. -/
@[simp]
theorem refine_id (x : NonabelianCechH1 IB IG n G U) :
    refine id (fun _ ↦ subset_rfl) x = x :=
  ind (fun _ _ ↦ rfl) x

/-- Refinement maps compose: refining along `τ` and then along `σ` is refining along `τ ∘ σ`. -/
@[simp]
theorem refine_refine (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (σ : ν → κ)
    (hσ : ∀ m, W m ⊆ V (σ m)) (x : NonabelianCechH1 IB IG n G U) :
    refine σ hσ (refine τ hτ x) = refine (τ ∘ σ) (fun m ↦ (hσ m).trans (hτ (σ m))) x :=
  ind (fun _ _ ↦ rfl) x

/-- Forgetting regularity commutes with cover refinement. -/
@[simp]
theorem ofLE_refine {m : ℕ∞ω} [LieGroup IG m G] (hmn : m ≤ n) (τ : κ → ι)
    (hτ : ∀ k, V k ⊆ U (τ k)) (x : NonabelianCechH1 IB IG n G U) :
    ofLE hmn (refine τ hτ x) = refine τ hτ (ofLE hmn x) :=
  ind (fun _ _ ↦ rfl) x

/-- The refinement map does not depend on the chosen refinement map of index sets. -/
theorem refine_eq_refine (τ τ' : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k))
    (hτ' : ∀ k, V k ⊆ U (τ' k)) :
    refine τ hτ = (refine τ' hτ' : NonabelianCechH1 IB IG n G U → _) :=
  funext <| ind fun _ hc ↦ mk_eq_mk_iff.2 (hc.isContMDiffCohomologous_comp τ τ' hτ hτ')

end NonabelianCechH1

/-! ### Pushforward along group homomorphisms -/

section Map

variable {EH HH EK HK : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK] {IK : ModelWithCorners 𝕜 EK HK}
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] {U : ι → Set B} {V : κ → Set B}

/-- Pushing a `C^n` cocycle forward along a `C^n` group homomorphism yields a `C^n` cocycle. -/
theorem IsContMDiffGroupCocycle.map {c : ι → ι → B → G} (hc : IsContMDiffGroupCocycle IB IG n U c)
    (ρ : G →* H) (hρ : ContMDiff IG IH n ρ) :
    IsContMDiffGroupCocycle IB IH n U fun i j b ↦ ρ (c i j b) :=
  ⟨fun i j k b hb ↦ by rw [← map_mul, hc.mul_eq i j k b hb],
    fun i j ↦ hρ.comp_contMDiffOn (hc.contMDiffOn i j)⟩

/-- Pushing `C^n`-cohomologous families forward along a `C^n` homomorphism preserves cohomology. -/
theorem IsContMDiffCohomologous.map {c c' : ι → ι → B → G}
    (h : IsContMDiffCohomologous IB IG n U c c') (ρ : G →* H) (hρ : ContMDiff IG IH n ρ) :
    IsContMDiffCohomologous IB IH n U (fun i j b ↦ ρ (c i j b)) fun i j b ↦ ρ (c' i j b) := by
  obtain ⟨k, hk, hcc'⟩ := h
  exact ⟨fun i b ↦ ρ (k i b), fun i ↦ hρ.comp_contMDiffOn (hk i),
    fun i j b hb ↦ by simp only [hcc' i j b hb, map_mul, map_inv]⟩

namespace NonabelianCechH1

variable [LieGroup IG n G]

/-- The **pushforward** of nonabelian Čech `H¹` along a `C^n` group homomorphism `ρ : G →* H`,
sending `[c]` to `[ρ ∘ c]`. -/
def map [LieGroup IH n H] (ρ : G →* H) (hρ : ContMDiff IG IH n ρ) :
    NonabelianCechH1 IB IG n G U → NonabelianCechH1 IB IH n H U :=
  Quotient.map (fun c ↦ ⟨fun i j b ↦ ρ (c.val i j b), c.property.map ρ hρ⟩) fun _ _ h ↦ h.map ρ hρ

/-- Pushforward of the class of a cocycle `c` is the class of `ρ ∘ c`. -/
@[simp] theorem map_mk [LieGroup IH n H] (ρ : G →* H) (hρ : ContMDiff IG IH n ρ)
    (c : ι → ι → B → G) (hc : IsContMDiffGroupCocycle IB IG n U c) :
    map ρ hρ (mk c hc) = mk (fun i j b ↦ ρ (c i j b)) (hc.map ρ hρ) := (rfl)

/-- Pushforward along a group homomorphism preserves the distinguished trivial class `1`. -/
@[simp] theorem map_one [LieGroup IH n H] (ρ : G →* H) (hρ : ContMDiff IG IH n ρ) :
    map ρ hρ (1 : NonabelianCechH1 IB IG n G U) = 1 :=
  mk_eq_mk_iff.2 <| .of_eqOn fun _ _ _ _ ↦ _root_.map_one ρ

/-- Pushforward along the identity homomorphism is the identity on Čech `H¹`. -/
@[simp] theorem map_id (x : NonabelianCechH1 IB IG n G U) :
    map (MonoidHom.id G) contMDiff_id x = x := ind (fun _ _ ↦ rfl) x

/-- Pushforward on Čech `H¹` is functorial under composition of `C^n` group homomorphisms. -/
@[simp] theorem map_map [LieGroup IH n H] [LieGroup IK n K] (ρ : G →* H) (hρ : ContMDiff IG IH n ρ)
    (σ : H →* K) (hσ : ContMDiff IH IK n σ) (x : NonabelianCechH1 IB IG n G U) :
    map σ hσ (map ρ hρ x) = map (σ.comp ρ) (hσ.comp hρ) x := ind (fun _ _ ↦ rfl) x

/-- Forgetting regularity commutes with pushforward along a `C^n` group homomorphism. -/
@[simp] theorem ofLE_map {m : ℕ∞ω} [LieGroup IG m G] [LieGroup IH n H] [LieGroup IH m H]
    (hmn : m ≤ n) (ρ : G →* H) (hρ : ContMDiff IG IH n ρ) (x : NonabelianCechH1 IB IG n G U) :
    ofLE hmn (map ρ hρ x) = map ρ (hρ.of_le hmn) (ofLE hmn x) := ind (fun _ _ ↦ rfl) x

/-- Pushforward along a group homomorphism commutes with cover refinement. -/
theorem refine_map [LieGroup IH n H] (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (ρ : G →* H)
    (hρ : ContMDiff IG IH n ρ) (x : NonabelianCechH1 IB IG n G U) :
    refine τ hτ (map ρ hρ x) = map ρ hρ (refine τ hτ x) := ind (fun _ _ ↦ rfl) x

end NonabelianCechH1

end Map

/-! ### The group of classes of a commutative Lie group -/

section CommGroup

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [ChartedSpace HG A]
  {U : ι → Set B} {V : κ → Set B} {c c' d d' : ι → ι → B → A}

/-- **The product of two cocycles.** For a commutative group `A` with `C^n` multiplication, the
pointwise product of two `C^n` cocycles is a `C^n` cocycle. For a Lie group `A`, these are the
transition functions of the tensor product of two principal `A`-bundles trivialized over the same
cover. -/
theorem IsContMDiffGroupCocycle.mul [ContMDiffMul IG n A]
    (hc : IsContMDiffGroupCocycle IB IG n U c) (hc' : IsContMDiffGroupCocycle IB IG n U c') :
    IsContMDiffGroupCocycle IB IG n U (c * c') where
  mul_eq i j k b hb := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, hc.mul_eq i j k b hb, hc'.mul_eq i j k b hb]
  contMDiffOn i j := (hc.contMDiffOn i j).mul (hc'.contMDiffOn i j)

/-- For a commutative group `A` with `C^n` multiplication, products of cohomologous families are
cohomologous, through the product of the cochains. -/
theorem IsContMDiffCohomologous.mul [ContMDiffMul IG n A]
    (h : IsContMDiffCohomologous IB IG n U c d) (h' : IsContMDiffCohomologous IB IG n U c' d') :
    IsContMDiffCohomologous IB IG n U (c * c') (d * d') := by
  obtain ⟨h, hh, hcd⟩ := h
  obtain ⟨h', hh', hcd'⟩ := h'
  refine ⟨h * h', fun i ↦ (hh i).mul (hh' i), fun i j b hb ↦ ?_⟩
  simp only [Pi.mul_apply, hcd i j b hb, hcd' i j b hb, mul_inv]
  ac_rfl

variable [LieGroup IG n A]

/-- **The inverse of a cocycle.** For a commutative Lie group `A`, the pointwise inverse of a
`C^n` cocycle is a `C^n` cocycle. These are the transition functions of the principal
`A`-bundle associated with the character `a ↦ a⁻¹`. -/
theorem IsContMDiffGroupCocycle.inv (hc : IsContMDiffGroupCocycle IB IG n U c) :
    IsContMDiffGroupCocycle IB IG n U c⁻¹ where
  mul_eq i j k b hb := by
    simp only [Pi.inv_apply]
    rw [← mul_inv, hc.mul_eq i j k b hb]
  contMDiffOn i j := (hc.contMDiffOn i j).inv

/-- For a commutative Lie group `A`, inverses of cohomologous families are cohomologous, through
the inverse cochain. -/
theorem IsContMDiffCohomologous.inv (h : IsContMDiffCohomologous IB IG n U c d) :
    IsContMDiffCohomologous IB IG n U c⁻¹ d⁻¹ := by
  obtain ⟨h, hh, hcd⟩ := h
  refine ⟨h⁻¹, fun i ↦ (hh i).inv, fun i j b hb ↦ ?_⟩
  simp only [Pi.inv_apply, hcd i j b hb, mul_inv, inv_inv]

namespace NonabelianCechH1

/-- The product of classes of cocycles of a commutative Lie group: the class of the pointwise
product of representatives. -/
instance instMul : Mul (NonabelianCechH1 IB IG n A U) :=
  ⟨lift (fun c hc ↦ lift (fun c' hc' ↦ mk (c * c') (hc.mul hc'))
      fun _ _ _ _ h' ↦ mk_eq_mk_iff.2 ((IsContMDiffCohomologous.refl c).mul h'))
    fun _ _ _ _ h ↦ funext <| ind fun c' _ ↦ by
      rw [lift_mk, lift_mk]
      exact mk_eq_mk_iff.2 (h.mul (IsContMDiffCohomologous.refl c'))⟩

/-- The inverse of a class of cocycles of a commutative Lie group: the class of the pointwise
inverse of a representative. -/
instance instInv : Inv (NonabelianCechH1 IB IG n A U) :=
  ⟨lift (fun c hc ↦ mk c⁻¹ hc.inv) fun _ _ _ _ h ↦ mk_eq_mk_iff.2 h.inv⟩

/-- The product of the classes of two cocycles is the class of their pointwise product. -/
@[simp]
theorem mk_mul (hc : IsContMDiffGroupCocycle IB IG n U c)
    (hc' : IsContMDiffGroupCocycle IB IG n U c') :
    mk c hc * mk c' hc' = mk (c * c') (hc.mul hc') :=
  (rfl)

/-- Forgetting regularity commutes with products. -/
@[simp]
theorem ofLE_mul {m : ℕ∞ω} [LieGroup IG m A] (hmn : m ≤ n) (x y : NonabelianCechH1 IB IG n A U) :
    ofLE hmn (x * y) = ofLE hmn x * ofLE hmn y :=
  ind (fun _ _ ↦ ind (fun _ _ ↦ rfl) y) x

/-- The inverse of the class of a cocycle is the class of its pointwise inverse. -/
@[simp]
theorem mk_inv (hc : IsContMDiffGroupCocycle IB IG n U c) : (mk c hc)⁻¹ = mk c⁻¹ hc.inv :=
  (rfl)

/-- Forgetting regularity commutes with inverses. -/
@[simp]
theorem ofLE_inv {m : ℕ∞ω} [LieGroup IG m A] (hmn : m ≤ n) (x : NonabelianCechH1 IB IG n A U) :
    ofLE hmn x⁻¹ = (ofLE hmn x)⁻¹ :=
  ind (fun _ _ ↦ rfl) x

/-- **The group of classes.** For a commutative Lie group `A`, the nonabelian Čech `H¹` is a
commutative group under the pointwise product of cocycles, with unit the base point `1`. For
`A` the circle, the product is the tensor product of principal circle bundles trivialized over
the cover, and the inverse is the dual bundle. -/
instance instCommGroup : CommGroup (NonabelianCechH1 IB IG n A U) where
  one := 1
  mul_assoc x y z := by
    induction x using ind with | mk c hc => ?_
    induction y using ind with | mk c' hc' => ?_
    induction z using ind with | mk c'' hc'' => ?_
    simp only [mk_mul, mul_assoc]
  one_mul x := by
    induction x using ind with | mk c hc => ?_
    simp only [one_def, mk_mul]
    exact mk_eq_mk_iff.2 <| .of_eqOn fun _ _ _ _ ↦ one_mul _
  mul_one x := by
    induction x using ind with | mk c hc => ?_
    simp only [one_def, mk_mul]
    exact mk_eq_mk_iff.2 <| .of_eqOn fun _ _ _ _ ↦ mul_one _
  inv_mul_cancel x := by
    induction x using ind with | mk c hc => ?_
    simp only [one_def, mk_inv, mk_mul]
    exact mk_eq_mk_iff.2 <| .of_eqOn fun _ _ _ _ ↦ inv_mul_cancel _
  mul_comm x y := by
    induction x using ind with | mk c hc => ?_
    induction y using ind with | mk c' hc' => ?_
    simp only [mk_mul, mul_comm]

/-- Refinement maps are multiplicative. -/
@[simp]
theorem refine_mul (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (x y : NonabelianCechH1 IB IG n A U) :
    refine τ hτ (x * y) = refine τ hτ x * refine τ hτ y := by
  induction x using ind with | mk c hc => ?_
  induction y using ind with | mk c' hc' => ?_
  simp only [mk_mul, refine_mk, Pi.mul_def]

/-- Refinement maps commute with inverses. -/
@[simp]
theorem refine_inv (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (x : NonabelianCechH1 IB IG n A U) :
    refine τ hτ x⁻¹ = (refine τ hτ x)⁻¹ := by
  induction x using ind with | mk c hc => ?_
  simp only [mk_inv, refine_mk, Pi.inv_def]

section Map

variable {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} {A' : Type*} [CommGroup A'] [TopologicalSpace A']
  [ChartedSpace HH A'] [LieGroup IH n A']

/-- Pushforward along a `C^n` homomorphism of commutative Lie groups is multiplicative. -/
@[simp]
theorem map_mul (ρ : A →* A') (hρ : ContMDiff IG IH n ρ) (x y : NonabelianCechH1 IB IG n A U) :
    map ρ hρ (x * y) = map ρ hρ x * map ρ hρ y := by
  induction x using ind with | mk c hc => ?_
  induction y using ind with | mk c' hc' => ?_
  simp only [mk_mul, map_mk, Pi.mul_def, _root_.map_mul]

/-- Pushforward along a `C^n` homomorphism of commutative Lie groups commutes with inverses. -/
@[simp]
theorem map_inv (ρ : A →* A') (hρ : ContMDiff IG IH n ρ) (x : NonabelianCechH1 IB IG n A U) :
    map ρ hρ x⁻¹ = (map ρ hρ x)⁻¹ := by
  induction x using ind with | mk c hc => ?_
  simp only [mk_inv, map_mk, Pi.inv_def, _root_.map_inv]

end Map

/-- **The inverse is the pushforward along inversion.** For a commutative Lie group `A`, pushing a
class forward along the homomorphism `a ↦ a⁻¹` gives its inverse. -/
@[simp]
theorem map_invMonoidHom (x : NonabelianCechH1 IB IG n A U) :
    map invMonoidHom (contMDiff_inv IG n) x = x⁻¹ := by
  induction x using ind with | mk c hc => ?_
  rw [mk_inv]
  -- `rw [map_mk]` misses: the instances of `invMonoidHom` and of `map` reach `MulOneClass A` along
  -- different paths, so the pattern only unifies up to instance unfolding.
  exact (map_mk _ _ c hc).trans (mk_eq_mk_iff.2 (.of_eqOn fun _ _ _ _ ↦ invMonoidHom_apply _))

end NonabelianCechH1

end CommGroup

/-! ### Pullback along `C^n` maps -/

section Comap

variable {EB' HB' EB'' HB'' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B'] [NormedAddCommGroup EB''] [NormedSpace 𝕜 EB''] [TopologicalSpace HB'']
  {IB'' : ModelWithCorners 𝕜 EB'' HB''} {B'' : Type*} [TopologicalSpace B''] [ChartedSpace HB'' B'']
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {U : ι → Set B} {f : B' → B}

/-- Pulling a `C^n` cocycle on `U` back along a `C^n` map `f` yields a `C^n` cocycle on the
inverse-image cover `f⁻¹(U i)`. -/
theorem IsContMDiffGroupCocycle.comap {c : ι → ι → B → G}
    (hc : IsContMDiffGroupCocycle IB IG n U c) (hf : ContMDiff IB' IB n f) :
    IsContMDiffGroupCocycle IB' IG n (fun i ↦ f ⁻¹' U i) fun i j b ↦ c i j (f b) :=
  ⟨fun i j k b hb ↦ hc.mul_eq i j k (f b) hb,
    fun i j ↦ (hc.contMDiffOn i j).comp hf.contMDiffOn fun _ hb ↦ hb⟩

/-- Pulling `C^n`-cohomologous families back along a `C^n` map preserves cohomology. -/
theorem IsContMDiffCohomologous.comap {c c' : ι → ι → B → G}
    (h : IsContMDiffCohomologous IB IG n U c c') (hf : ContMDiff IB' IB n f) :
    IsContMDiffCohomologous IB' IG n (fun i ↦ f ⁻¹' U i) (fun i j b ↦ c i j (f b))
      fun i j b ↦ c' i j (f b) := by
  obtain ⟨k, hk, hcc'⟩ := h
  exact ⟨fun i b ↦ k i (f b), fun i ↦ (hk i).comp hf.contMDiffOn fun _ hb ↦ hb,
    fun i j b hb ↦ hcc' i j (f b) hb⟩

namespace NonabelianCechH1

variable [LieGroup IG n G]

/-- The **pullback** of nonabelian Čech `H¹` along a `C^n` map `f : B' → B`, sending the class of a
cocycle `c` on `U` to the class of `c ∘ f` on the inverse-image cover `f⁻¹(U i)`. -/
def comap (hf : ContMDiff IB' IB n f) :
    NonabelianCechH1 IB IG n G U → NonabelianCechH1 IB' IG n G fun i ↦ f ⁻¹' U i :=
  Quotient.map (fun c ↦ ⟨fun i j b ↦ c.val i j (f b), c.property.comap hf⟩) fun _ _ h ↦ h.comap hf

/-- Pullback of the class of a cocycle `c` is the class of `c ∘ f`. -/
@[simp] theorem comap_mk (hf : ContMDiff IB' IB n f) (c : ι → ι → B → G)
    (hc : IsContMDiffGroupCocycle IB IG n U c) :
    comap hf (mk c hc) = mk (fun i j b ↦ c i j (f b)) (hc.comap hf) := (rfl)

/-- Pullback preserves the base point. -/
@[simp] theorem comap_one (hf : ContMDiff IB' IB n f) :
    comap hf (1 : NonabelianCechH1 IB IG n G U) = 1 := (rfl)

/-- Pullback along the identity is the identity. -/
@[simp] theorem comap_id (x : NonabelianCechH1 IB IG n G U) :
    comap (contMDiff_id (I := IB)) x = x := ind (fun _ _ ↦ rfl) x

/-- Pullbacks compose: pulling back along `f` and then along `g` is pulling back along `f ∘ g`. -/
@[simp] theorem comap_comap (hf : ContMDiff IB' IB n f) {g : B'' → B'}
    (hg : ContMDiff IB'' IB' n g) (x : NonabelianCechH1 IB IG n G U) :
    comap hg (comap hf x) = comap (hf.comp hg) x := ind (fun _ _ ↦ rfl) x

/-- Forgetting regularity commutes with pullback along a `C^n` map. -/
@[simp] theorem ofLE_comap {m : ℕ∞ω} [LieGroup IG m G] (hmn : m ≤ n) (hf : ContMDiff IB' IB n f)
    (x : NonabelianCechH1 IB IG n G U) :
    ofLE hmn (comap hf x) = comap (hf.of_le hmn) (ofLE hmn x) := ind (fun _ _ ↦ rfl) x

/-- Pullback commutes with cover refinement. -/
theorem comap_refine {V : κ → Set B} (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k))
    (hf : ContMDiff IB' IB n f) (x : NonabelianCechH1 IB IG n G U) :
    comap hf (refine τ hτ x) = refine τ (fun k ↦ Set.preimage_mono (f := f) (hτ k)) (comap hf x) :=
  ind (fun _ _ ↦ rfl) x

/-- Pullback along a `C^n` map commutes with pushforward along a `C^n` group homomorphism. -/
theorem comap_map [LieGroup IH n H] (hf : ContMDiff IB' IB n f) (ρ : G →* H)
    (hρ : ContMDiff IG IH n ρ) (x : NonabelianCechH1 IB IG n G U) :
    comap hf (map ρ hρ x) = map ρ hρ (comap hf x) :=
  ind (fun _ _ ↦ rfl) x

section CommGroup

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [ChartedSpace HG A] [LieGroup IG n A]

/-- Pullback is multiplicative. -/
@[simp]
theorem comap_mul (hf : ContMDiff IB' IB n f) (x y : NonabelianCechH1 IB IG n A U) :
    comap hf (x * y) = comap hf x * comap hf y := by
  induction x using ind with | mk c hc => ?_
  induction y using ind with | mk c' hc' => ?_
  simp only [mk_mul, comap_mk, Pi.mul_def]

/-- Pullback commutes with inverses. -/
@[simp]
theorem comap_inv (hf : ContMDiff IB' IB n f) (x : NonabelianCechH1 IB IG n A U) :
    comap hf x⁻¹ = (comap hf x)⁻¹ := by
  induction x using ind with | mk c hc => ?_
  simp only [mk_inv, comap_mk, Pi.inv_def]

end CommGroup

end NonabelianCechH1

end Comap

end TauCeti
