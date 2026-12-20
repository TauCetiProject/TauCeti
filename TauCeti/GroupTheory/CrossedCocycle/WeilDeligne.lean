/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Weil–Deligne parameters with values in a group with a finite Galois action

Let `Ĥ` be the dual group of a reductive group over a local field. The Weil group `W` acts on `Ĥ`
through a finite quotient `Q`. Over a `ℚ_ℓ`-algebra `Λ`, a **Weil–Deligne parameter** is a pair
`(c, N)` of a crossed cocycle `c : W → Ĥ(Λ)`, which is trivial on an open subgroup, and an element
`N` of the nilpotent cone of `Lie(Ĥ) ⊗ Λ` such that

  `Ad (c w) (w • N) = q ^ (-deg w) • N`.

This file defines these pairs and the gauge action of `Ĥ(Λ)` on them,
`h • (c, N) = (h • c, Ad h N)`. The data on which the definition depends are a discrete group `Q`
that acts on a group `H`, a continuous homomorphism `η : W → Q`, a representation `Ad` of `H ⋊ Q`
on a module `𝔤`, a subset `𝒩` of `𝔤` and a character `χ` of `W`. The relation is then
`Ad (c w, η w) N = χ w • N`: the monodromy is an eigenvector for the homomorphism
`W → H ⋊ Q` attached to `c`.

For `H = GL(V)`, the trivial group `Q` and the conjugation action on `End V` with its nilpotent
endomorphisms, these are the parameters `TauCeti.WeilDeligneParameter`
(`TauCeti.CrossedWeilDeligneParameter.equivWeilDeligneParameter`).

## Main definitions

* `TauCeti.CrossedWeilDeligneParameter`: Weil–Deligne parameters for `H ⋊ Q`.
* `TauCeti.CrossedWeilDeligneParameter.gauge`: the gauge action of `H`.
* `TauCeti.CrossedWeilDeligneParameter.ofCocycle`: the parameter with monodromy zero.
* `TauCeti.CrossedWeilDeligneParameter.map`: change of coefficients.
* `TauCeti.CrossedWeilDeligneParameter.equivWeilDeligneParameter`: the comparison for `GL(V)`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4](https://arxiv.org/abs/2102.13459)
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1.
-/

public section

namespace TauCeti

open SemidirectProduct (inl)

variable {W H Q Λ 𝔤 : Type*} [Group W] [TopologicalSpace W] [Group H] [Group Q]
  [TopologicalSpace Q] {β : Q →* MulAut H} [CommRing Λ] [AddCommGroup 𝔤] [Module Λ 𝔤]

/-- A **Weil–Deligne parameter** for a group `H` with an action `β` of a discrete group `Q`, where
`W` acts through `η : W → Q`: a crossed cocycle of `W` in `H` which is trivial on an open subgroup,
and an element `N ∈ 𝒩` on which `w` acts through `Ad (c w, η w)` as the scalar `χ w`. In the case
of interest `Ad` is the action of `H ⋊ Q` on the Lie algebra of `H`, `𝒩` is the nilpotent cone and
`χ w = q ^ (-deg w)` for the geometric degree. -/
@[ext]
structure CrossedWeilDeligneParameter (β : Q →* MulAut H) (η : W →ₜ* Q)
    (Ad : Representation Λ (H ⋊[β] Q) 𝔤) (𝒩 : Set 𝔤) (χ : W →* Λˣ) where
  /-- The crossed cocycle of a parameter. -/
  cocycle : CrossedCocycle (β.comp η.toMonoidHom)
  /-- The crossed cocycle is trivial on an open subgroup. -/
  exists_openSubgroup : ∃ U : OpenSubgroup W, ∀ w ∈ U, cocycle w = 1
  /-- The monodromy of a parameter. -/
  monodromy : 𝔤
  /-- The monodromy is in the given cone. -/
  monodromy_mem : monodromy ∈ 𝒩
  /-- An element `w` scales the monodromy by `χ w`. -/
  apply_monodromy (w : W) : Ad (cocycle.toSemidirectHom w) monodromy = (χ w : Λ) • monodromy

namespace CrossedWeilDeligneParameter

variable {η : W →ₜ* Q} {Ad : Representation Λ (H ⋊[β] Q) 𝔤} {𝒩 : Set 𝔤} {χ : W →* Λˣ}

section Gauge

variable [DiscreteTopology Q] (h𝒩 : ∀ h : H, Set.MapsTo (Ad (inl h)) 𝒩 𝒩)

/-- The kernel of the action on the coefficients is open. -/
private theorem exists_openSubgroup_map_eq_one (η : W →ₜ* Q) :
    ∃ U : OpenSubgroup W, ∀ w ∈ U, η w = 1 :=
  ⟨⟨η.toMonoidHom.ker, (isOpen_discrete {1}).preimage η.continuous_toFun⟩, fun _ hw ↦ hw⟩

/-- Triviality on an open subgroup is invariant under gauge. -/
theorem exists_openSubgroup_smul (h : H) {c : CrossedCocycle (β.comp η.toMonoidHom)}
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    ∃ U : OpenSubgroup W, ∀ w ∈ U, (h • c) w = 1 := by
  obtain ⟨U, hU⟩ := hc
  obtain ⟨V, hV⟩ := exists_openSubgroup_map_eq_one η
  refine ⟨U ⊓ V, fun w hw ↦ ?_⟩
  simp [hU w hw.1, hV w hw.2]

/-- **Gauge** by `h : H` sends `(c, N)` to `(h • c, Ad h N)`. -/
def gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    CrossedWeilDeligneParameter β η Ad 𝒩 χ where
  cocycle := h • D.cocycle
  exists_openSubgroup := exists_openSubgroup_smul h D.exists_openSubgroup
  monodromy := Ad (inl h) D.monodromy
  monodromy_mem := h𝒩 h D.monodromy_mem
  apply_monodromy w := by
    rw [CrossedCocycle.toSemidirectHom_smul, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, Representation.inv_self_apply, D.apply_monodromy, map_smul]

@[simp]
theorem cocycle_gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.gauge h𝒩 h).cocycle = h • D.cocycle :=
  (rfl)

@[simp]
theorem monodromy_gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.gauge h𝒩 h).monodromy = Ad (inl h) D.monodromy :=
  (rfl)

@[simp]
theorem gauge_one (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) : D.gauge h𝒩 1 = D := by
  ext <;> simp

theorem gauge_mul (h h' : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    D.gauge h𝒩 (h * h') = (D.gauge h𝒩 h').gauge h𝒩 h := by
  ext <;> simp [mul_assoc]

end Gauge

section OfCocycle

variable (Ad χ) (h0 : (0 : 𝔤) ∈ 𝒩)

/-- The parameter with monodromy zero of a crossed cocycle which is trivial on an open subgroup. -/
def ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : CrossedWeilDeligneParameter β η Ad 𝒩 χ where
  cocycle := c
  exists_openSubgroup := hc
  monodromy := 0
  monodromy_mem := h0
  apply_monodromy w := by simp

@[simp]
theorem cocycle_ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : (ofCocycle Ad χ h0 c hc).cocycle = c :=
  (rfl)

@[simp]
theorem monodromy_ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : (ofCocycle Ad χ h0 c hc).monodromy = 0 :=
  (rfl)

/-- A parameter comes from its crossed cocycle exactly when its monodromy is zero. -/
theorem ofCocycle_cocycle_eq_iff (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    ofCocycle Ad χ h0 D.cocycle D.exists_openSubgroup = D ↔ D.monodromy = 0 :=
  ⟨fun h ↦ by rw [← h, monodromy_ofCocycle], fun h ↦ by ext <;> simp [h]⟩

/-- The gauge action on parameters with monodromy zero is the gauge action on crossed cocycles. -/
theorem gauge_ofCocycle [DiscreteTopology Q] (h𝒩 : ∀ h : H, Set.MapsTo (Ad (inl h)) 𝒩 𝒩) (h : H)
    (c : CrossedCocycle (β.comp η.toMonoidHom)) (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    (ofCocycle Ad χ h0 c hc).gauge h𝒩 h =
      ofCocycle Ad χ h0 (h • c) (exists_openSubgroup_smul h hc) := by
  ext <;> simp

end OfCocycle

section Map

variable {H' Λ' 𝔤' : Type*} [Group H'] {β' : Q →* MulAut H'} [CommRing Λ'] [AddCommGroup 𝔤']
  [Module Λ' 𝔤'] {Ad' : Representation Λ' (H' ⋊[β'] Q) 𝔤'} {𝒩' : Set 𝔤'} {χ' : W →* Λ'ˣ}
  {σ : Λ →+* Λ'}

/-- **Change of coefficients.** A `Q`-equivariant homomorphism `f : H → H'` and a compatible
semilinear map `g : 𝔤 → 𝔤'`, which maps the cone `𝒩` to `𝒩'`, send `(c, N)` to `(f ∘ c, g N)`. -/
def map (f : H →* H') (hf : ∀ q x, f (β q x) = β' q (f x)) (g : 𝔤 →ₛₗ[σ] 𝔤')
    (hg : ∀ x N, g (Ad x N) = Ad' ⟨f x.left, x.right⟩ (g N)) (h𝒩 : Set.MapsTo g 𝒩 𝒩')
    (hχ : ∀ w, σ (χ w) = χ' w) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    CrossedWeilDeligneParameter β' η Ad' 𝒩' χ' where
  cocycle := D.cocycle.map f fun w ↦ hf (η w)
  exists_openSubgroup :=
    have ⟨U, hU⟩ := D.exists_openSubgroup
    ⟨U, fun w hw ↦ by simp [hU w hw]⟩
  monodromy := g D.monodromy
  monodromy_mem := h𝒩 D.monodromy_mem
  apply_monodromy w := by
    have h := congrArg g (D.apply_monodromy w)
    rw [hg, map_smulₛₗ, hχ] at h
    rw [← h]
    congr 2
    ext <;> simp

end Map

/-! ### The comparison for `GL(V)` -/

section GeneralLinear

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable (E V) in
/-- The conjugation action of `GL(V)` on the endomorphisms of `V`, as a representation of the
semidirect product with the trivial group. -/
def conjRepresentation : Representation E
    (LinearMap.GeneralLinearGroup E V ⋊[(1 : Unit →* MulAut _)] Unit) (Module.End E V) where
  toFun x := LinearMap.mulLeft E (x.left : Module.End E V) ∘ₗ
    LinearMap.mulRight E ((x.left⁻¹ : LinearMap.GeneralLinearGroup E V) : Module.End E V)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

@[simp]
theorem conjRepresentation_apply
    (x : LinearMap.GeneralLinearGroup E V ⋊[(1 : Unit →* MulAut _)] Unit) (N : Module.End E V) :
    conjRepresentation E V x N =
      x.left * N * ((x.left⁻¹ : LinearMap.GeneralLinearGroup E V) : Module.End E V) := by
  simp [conjRepresentation, mul_assoc]

/-- The character `w ↦ q ^ deg w` of `W`. -/
def degreeCharacter (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : (q : E) ≠ 0) : W →* Eˣ :=
  (zpowersHom Eˣ (Units.mk0 (q : E) hq)).comp deg

omit [TopologicalSpace W] in
@[simp]
theorem coe_degreeCharacter (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : (q : E) ≠ 0) (w : W) :
    (degreeCharacter deg hq w : E) = (q : E) ^ (deg w).toAdd := by
  simp [degreeCharacter]

/-- The crossed cocycle, for the trivial group `Q`, of a representation on `V`. -/
private def cocycleOfRepresentation (r : Representation E W V) :
    CrossedCocycle ((1 : Unit →* MulAut (LinearMap.GeneralLinearGroup E V)).comp
      (1 : W →ₜ* Unit).toMonoidHom) where
  toFun := r.toHomUnits
  map_mul' w w' := by simp

private theorem coe_cocycleOfRepresentation (r : Representation E W V) (w : W) :
    ((cocycleOfRepresentation r w : LinearMap.GeneralLinearGroup E V) : Module.End E V) = r w :=
  rfl

private theorem coe_inv_cocycleOfRepresentation (r : Representation E W V) (w : W) :
    (((cocycleOfRepresentation r w)⁻¹ : LinearMap.GeneralLinearGroup E V) : Module.End E V) =
      r w⁻¹ :=
  rfl

variable [IsTopologicalGroup W]

/-- **The comparison with Weil–Deligne parameters on a vector space.** For `H = GL(V)`, the trivial
group `Q`, the conjugation action on `End V` and its nilpotent endomorphisms, the parameters of this
file are the raw Weil–Deligne parameters on `V`. -/
def equivWeilDeligneParameter (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : (q : E) ≠ 0) :
    CrossedWeilDeligneParameter (1 : Unit →* MulAut (LinearMap.GeneralLinearGroup E V))
      (1 : W →ₜ* Unit) (conjRepresentation E V) {N | IsNilpotent N} (degreeCharacter deg hq) ≃
      WeilDeligneParameter E W V deg q where
  toFun D :=
    { r := (Units.coeHom _).comp
        { toFun := D.cocycle
          map_one' := D.cocycle.apply_one
          map_mul' := fun w w' ↦ by simp [D.cocycle.apply_mul] }
      isOpen_ker := by
        obtain ⟨U, hU⟩ := D.exists_openSubgroup
        refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun w hw ↦ ?_) U.isOpen
        simp [MonoidHom.mem_ker, hU w hw]
      N := D.monodromy
      isNilpotent_N := D.monodromy_mem
      conj_N := fun w ↦ by simpa using D.apply_monodromy w }
  invFun D :=
    { cocycle := by exact cocycleOfRepresentation D.r
      exists_openSubgroup := by
        exact ⟨⟨D.r.ker, D.isOpen_ker⟩, fun w hw ↦ Units.ext hw⟩
      monodromy := D.N
      monodromy_mem := D.isNilpotent_N
      apply_monodromy := fun w ↦ by
        rw [conjRepresentation_apply, CrossedCocycle.left_toSemidirectHom,
          coe_cocycleOfRepresentation, coe_inv_cocycleOfRepresentation, coe_degreeCharacter]
        exact D.conj_N w }
  left_inv D := by
    refine CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦ Units.ext ?_) rfl
    rfl
  right_inv D := by
    cases D
    rfl

end GeneralLinear

end CrossedWeilDeligneParameter

end TauCeti
