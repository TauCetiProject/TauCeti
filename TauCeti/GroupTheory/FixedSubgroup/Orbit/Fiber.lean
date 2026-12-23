/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup.Orbit.Basic
public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist

/-!
# Fixed points in an orbit and fibres of twisted conjugacy classes

Let a group `G` with an endomorphism `σ` act on a set `X`, let `φ : X → X` be `σ`-equivariant, and
let `x₀` be a point fixed by `φ`. Let `κ : A → G` be an injective homomorphism onto the stabilizer
of `x₀` that intertwines an endomorphism `τ` of `A` with `σ`. For `b : G` write `J_b` for the
subgroup of the `h` with `b * σ h * b⁻¹ = h`, the twisted centralizer of `b`. It acts on the
points `x` with `b • φ x = x`.

The `J_b`-orbits of the points `x` with `b • φ x = x` in the `G`-orbit of `x₀` correspond
bijectively to the classes in `H¹(τ, A)` that map to the class of `b` in `H¹(σ, G)`
(`MulActionHom.fixedPointsFiberEquiv`). The orbit of `y • x₀` corresponds to the class of
`y⁻¹ * b * σ y`. Both sides are fibres: the left side is the fibre over the orbit of `x₀` of the
map `J_b \ X^(bφ) → G \ X`.

For `G` acting on itself by conjugation and an element `g` fixed by `σ` with centralizer `κ(A)`,
the conjugacy classes of `J_b` that lie in the conjugacy class of `g` in `G` correspond to the
fibre of `H¹(τ, A) → H¹(σ, G)` over the class of `b`
(`MonoidHom.TwistedConjClasses.conjClassesFiberEquiv`). For the points of a reductive group over
the completion of the maximal unramified extension of a local field, with `σ` the Frobenius and `g`
strongly regular semisimple with centralizer the torus `T`, the class attached to `y * g * y⁻¹` is
the relative invariant `inv[b](g, y * g * y⁻¹)` in Kottwitz's set `B(T)`. The action on tuples by
simultaneous conjugation gives the same statement for several elements.

## Main declarations

* `MulActionHom.smul_mem_fixedPoints_innerTwist_iff`: `y • x₀` is fixed by `x ↦ b • φ x`
  exactly when `y⁻¹ * b * σ y` fixes `x₀`.
* `MulActionHom.fixedPointsFiberEquiv`: the bijection for an orbit, with its values
  `MulActionHom.coe_fixedPointsFiberEquiv_mk` and `MulActionHom.coe_fixedPointsFiberEquiv_symm_mk`,
  and its naturality `MulActionHom.map_fixedPointsFiberEquiv_mk`.
* `MonoidHom.TwistedConjClasses.conj_mem_fixedSubgroup_conj_comp_iff`: for `σ g = g`, when
  `y * g * y⁻¹` lies in the twisted centralizer of `b`.
* `MonoidHom.TwistedConjClasses.conjClassesFiberEquiv`: the bijection for conjugacy classes, with
  its values and its naturality.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2: Definition 3.2.2, Fact 3.2.3 and Remark 3.2.5 (the last one for
  injectivity).
* C. Fu, *Stability of elliptic Fargues–Scholze L-packets*, arXiv:2501.00652, Lemma 4.2.7
  (surjectivity, stated there for elliptic `g`).
-/

public section

open TauCeti MulAction

namespace MulActionHom

open MonoidHom

variable {G A X : Type*} [Group G] [Group A] [MulAction G X] {σ : G →* G} {τ : A →* A}
  {φ : X →ₑ[σ] X} {x₀ : X} {κ : A →* G} {b : G}

/-- For a point `x₀` fixed by a `σ`-equivariant map `φ`, the translate `y • x₀` is fixed by
`x ↦ b • φ x` exactly when `y⁻¹ * b * σ y` fixes `x₀`. -/
theorem smul_mem_fixedPoints_innerTwist_iff (hx₀ : φ x₀ = x₀) (y : G) :
    y • x₀ ∈ (φ.innerTwist b).fixedPoints ↔
      y⁻¹ * b * σ y ∈ stabilizer G x₀ := by
  rw [mem_fixedPoints, map_smul_eq_smul_iff_of_map_eq_smul _ (h := b)
    (by rw [innerTwist_apply, hx₀])]
  simp [mul_assoc]

/-- Two points `y • x₀` and `z • x₀` fixed by `x ↦ b • φ x` lie in one orbit of the twisted
centralizer of `b` exactly when `y⁻¹ * b * σ y` and `z⁻¹ * b * σ z` are twisted conjugate under
the stabilizer of `x₀`. -/
theorem twistedConjClassesMk_eq_mk_iff_quotientMk_eq (hκ : κ.comp τ = σ.comp κ)
    (hinj : Function.Injective κ) (hrange : κ.range = stabilizer G x₀)
    {p q : (φ.innerTwist b).fixedPoints}
    {y z : G} (hp : (p : X) = y • x₀) (hq : (q : X) = z • x₀) {s t : A}
    (hs : κ s = y⁻¹ * b * σ y) (ht : κ t = z⁻¹ * b * σ z) :
    TwistedConjClasses.mk τ s = TwistedConjClasses.mk τ t ↔
      Quotient.mk (orbitRel (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)) _) p =
        Quotient.mk _ q := by
  have hκσ (a : A) : κ (τ a) = σ (κ a) := DFunLike.congr_fun hκ a
  rw [SubMulAction.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq, hp, hq,
    MonoidHom.exists_mem_fixedSubgroup_smul_smul_eq_iff, ← hrange,
    TwistedConjClasses.mk_eq_mk_iff]
  simp only [MonoidHom.mem_range, exists_exists_eq_and, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine exists_congr fun a ↦ ?_
  have hleft : (κ a)⁻¹ * (y⁻¹ * (b * σ y * b⁻¹)) * (b * σ (κ a) * b⁻¹) =
      (κ a)⁻¹ * κ s * σ (κ a) * b⁻¹ := by rw [hs]; group
  have hright : z⁻¹ * (b * σ z * b⁻¹) = κ t * b⁻¹ := by rw [ht]; group
  rw [hleft, hright, mul_left_inj, ← hinj.eq_iff, map_mul, map_mul, map_inv, hκσ,
    mul_inv_eq_iff_eq_mul, mul_assoc (κ a)⁻¹, inv_mul_eq_iff_eq_mul, eq_comm]

/-- A point fixed by `x ↦ b • φ x` in the orbit of `x₀` is `y • x₀` for some `y`, and
`y⁻¹ * b * σ y` is the image of an element of `A`. -/
private theorem exists_fiber_rep (hx₀ : φ x₀ = x₀) (hrange : κ.range = stabilizer G x₀)
    (p : (φ.innerTwist b).fixedPoints)
    (hp : Quotient.mk (orbitRel G X) (p : X) = Quotient.mk _ x₀) :
    ∃ (y : G) (t : A), (p : X) = y • x₀ ∧ κ t = y⁻¹ * b * σ y := by
  obtain ⟨y, hy⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hp))
  obtain ⟨t, ht⟩ : y⁻¹ * b * σ y ∈ κ.range :=
    hrange ▸ (smul_mem_fixedPoints_innerTwist_iff hx₀ y).mp (hy ▸ p.property)
  exact ⟨y, t, hy.symm, ht⟩

/-- Each orbit over the orbit of `x₀` has a class over the class of `b`, computed by a
representative `y • x₀`. -/
private theorem exists_fiber_class (hx₀ : φ x₀ = x₀) (hκ : κ.comp τ = σ.comp κ)
    (hrange : κ.range = stabilizer G x₀)
    (q : {q : orbitRel.Quotient (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
        (φ.innerTwist b).fixedPoints //
      SubMulAction.orbitRelQuotientMap _ q = Quotient.mk (orbitRel G X) x₀}) :
    ∃ c : {c : τ.TwistedConjClasses //
        TwistedConjClasses.map κ hκ c = TwistedConjClasses.mk σ b},
      ∃ p y t, q.val = Quotient.mk _ p ∧ (p : X) = y • x₀ ∧ κ t = y⁻¹ * b * σ y ∧
        c.val = TwistedConjClasses.mk τ t := by
  obtain ⟨q, hq⟩ := q
  induction q using Quotient.inductionOn with | h p =>
  rw [SubMulAction.orbitRelQuotientMap_mk] at hq
  obtain ⟨y, t, hy, ht⟩ := exists_fiber_rep hx₀ hrange p hq
  exact ⟨⟨TwistedConjClasses.mk τ t, by
    rw [TwistedConjClasses.map_mk, ht, TwistedConjClasses.mk_inv_mul_mul]⟩,
    p, y, t, rfl, hy, ht, rfl⟩

/-- **The fixed points in an orbit and the fibre of twisted conjugacy classes.** Let `x₀` be a
point fixed by a `σ`-equivariant map `φ`, and let `κ` identify `A`, with its endomorphism `τ`,
with the stabilizer of `x₀`. The orbits of the twisted centralizer of `b` on the points of the
orbit of `x₀` that are fixed by `x ↦ b • φ x` correspond to the classes of `H¹(τ, A)` over the
class of `b` in `H¹(σ, G)`. The orbit of `y • x₀` corresponds to the class of `y⁻¹ * b * σ y`. -/
noncomputable def fixedPointsFiberEquiv (hx₀ : φ x₀ = x₀) (hκ : κ.comp τ = σ.comp κ)
    (hinj : Function.Injective κ) (hrange : κ.range = stabilizer G x₀) (b : G) :
    {q : orbitRel.Quotient (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
        (φ.innerTwist b).fixedPoints //
      SubMulAction.orbitRelQuotientMap _ q = Quotient.mk (orbitRel G X) x₀} ≃
    {c : τ.TwistedConjClasses // TwistedConjClasses.map κ hκ c = TwistedConjClasses.mk σ b} :=
  Equiv.ofBijective (fun q ↦ (exists_fiber_class hx₀ hκ hrange q).choose) <| by
    refine ⟨fun q q' h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨p, y, s, hq, hp, hs, hc⟩ := (exists_fiber_class hx₀ hκ hrange q).choose_spec
      obtain ⟨p', z, t, hq', hp', ht, hc'⟩ := (exists_fiber_class hx₀ hκ hrange q').choose_spec
      refine Subtype.ext (hq.trans (Eq.trans ?_ hq'.symm))
      exact (twistedConjClassesMk_eq_mk_iff_quotientMk_eq hκ hinj hrange hp hp' hs ht).mp
        (hc.symm.trans ((congrArg Subtype.val h).trans hc'))
    · obtain ⟨t, rfl⟩ := TwistedConjClasses.mk_surjective τ c
      rw [TwistedConjClasses.map_mk, TwistedConjClasses.mk_eq_mk_iff] at hc
      obtain ⟨x, hx⟩ := hc
      have ht : κ t = x⁻¹⁻¹ * b * σ x⁻¹ := by rw [inv_inv, map_inv, hx]
      have hfix := (smul_mem_fixedPoints_innerTwist_iff (b := b) hx₀ x⁻¹).mpr
        (ht ▸ hrange ▸ ⟨t, rfl⟩)
      let q : {q : orbitRel.Quotient (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
          (φ.innerTwist b).fixedPoints //
          SubMulAction.orbitRelQuotientMap _ q = Quotient.mk (orbitRel G X) x₀} :=
        ⟨Quotient.mk _ ⟨x⁻¹ • x₀, hfix⟩, by
          rw [SubMulAction.orbitRelQuotientMap_mk]
          exact orbitRel.Quotient.quotient_smul_eq⟩
      obtain ⟨p, y, s, hq, hp, hs, hc⟩ := (exists_fiber_class hx₀ hκ hrange q).choose_spec
      exact ⟨q, Subtype.ext (hc.trans
        ((twistedConjClassesMk_eq_mk_iff_quotientMk_eq hκ hinj hrange hp rfl hs ht).mpr hq.symm))⟩

section Values

variable (hx₀ : φ x₀ = x₀) (hκ : κ.comp τ = σ.comp κ) (hinj : Function.Injective κ)
  (hrange : κ.range = stabilizer G x₀)
  {p : (φ.innerTwist b).fixedPoints}

/-- The bijection `fixedPointsFiberEquiv` sends the orbit of `y • x₀` to the class of
`y⁻¹ * b * σ y`, for every `y` that carries `x₀` to the given point. -/
theorem coe_fixedPointsFiberEquiv_mk {y : G} (hp : (p : X) = y • x₀) {t : A}
    (ht : κ t = y⁻¹ * b * σ y)
    (h : SubMulAction.orbitRelQuotientMap _ (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    (fixedPointsFiberEquiv hx₀ hκ hinj hrange b ⟨Quotient.mk _ p, h⟩ : τ.TwistedConjClasses) =
      TwistedConjClasses.mk τ t := by
  obtain ⟨p', z, s, hq, hp', hs, hc⟩ :=
    (exists_fiber_class hx₀ hκ hrange ⟨Quotient.mk _ p, h⟩).choose_spec
  exact hc.trans
    ((twistedConjClassesMk_eq_mk_iff_quotientMk_eq hκ hinj hrange hp' hp hs ht).mpr hq.symm)

/-- The inverse of `fixedPointsFiberEquiv` sends the class of `t` to the orbit of `y • x₀`, for
every `y` with `κ t = y⁻¹ * b * σ y`. -/
theorem coe_fixedPointsFiberEquiv_symm_mk {y : G} (hp : (p : X) = y • x₀) {t : A}
    (ht : κ t = y⁻¹ * b * σ y)
    (h : TwistedConjClasses.map κ hκ (TwistedConjClasses.mk τ t) = TwistedConjClasses.mk σ b) :
    ((fixedPointsFiberEquiv hx₀ hκ hinj hrange b).symm ⟨TwistedConjClasses.mk τ t, h⟩).val =
      Quotient.mk _ p := by
  have hq : SubMulAction.orbitRelQuotientMap _ (Quotient.mk _ p) =
      Quotient.mk (orbitRel G X) x₀ := by
    rw [SubMulAction.orbitRelQuotientMap_mk, hp]
    exact orbitRel.Quotient.quotient_smul_eq
  exact congrArg Subtype.val <| show (fixedPointsFiberEquiv hx₀ hκ hinj hrange b).symm _ =
    ⟨Quotient.mk _ p, hq⟩ from (Equiv.symm_apply_eq _).mpr <| Subtype.ext
      (coe_fixedPointsFiberEquiv_mk hx₀ hκ hinj hrange hp ht hq).symm

/-- **Naturality of `fixedPointsFiberEquiv`**, together with the change of `b` in its class. Let
`f : G → G'` and `ψ : X → X'` be compatible with all the data, and let `f' : A → A'` be the map
on stabilizers. If `b' = g * f b * (σ' g)⁻¹`, the class of the point `g • ψ p` for `b'` is the
image under `f'` of the class of the point `p` for `b`. -/
theorem map_fixedPointsFiberEquiv_mk {G' A' X' : Type*} [Group G'] [Group A'] [MulAction G' X']
    {σ' : G' →* G'} {τ' : A' →* A'} {φ' : X' →ₑ[σ'] X'} {x₀' : X'} {κ' : A' →* G'} {b' : G'}
    (hx₀' : φ' x₀' = x₀') (hκ' : κ'.comp τ' = σ'.comp κ') (hinj' : Function.Injective κ')
    (hrange' : κ'.range = stabilizer G' x₀') {f : G →* G'} (hf : f.comp σ = σ'.comp f)
    {f' : A →* A'} (hf' : f'.comp τ = τ'.comp f') (hfκ : κ'.comp f' = f.comp κ)
    (ψ : X →ₑ[f] X') (hψ : ψ x₀ = x₀') {g : G'} (hb : g * f b * (σ' g)⁻¹ = b')
    {p' : (φ'.innerTwist b').fixedPoints}
    (hp' : (p' : X') = g • ψ p)
    (h : SubMulAction.orbitRelQuotientMap _ (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀)
    (h' : SubMulAction.orbitRelQuotientMap _ (Quotient.mk _ p') =
      Quotient.mk (orbitRel G' X') x₀') :
    TwistedConjClasses.map f' hf'
        (fixedPointsFiberEquiv hx₀ hκ hinj hrange b ⟨Quotient.mk _ p, h⟩).val =
      (fixedPointsFiberEquiv hx₀' hκ' hinj' hrange' b' ⟨Quotient.mk _ p', h'⟩).val := by
  have hfκt (a : A) : κ' (f' a) = f (κ a) := DFunLike.congr_fun hfκ a
  obtain ⟨y, t, hy, ht⟩ := exists_fiber_rep hx₀ hrange p
    ((SubMulAction.orbitRelQuotientMap_mk _ p).symm.trans h)
  rw [coe_fixedPointsFiberEquiv_mk hx₀ hκ hinj hrange hy ht, TwistedConjClasses.map_mk]
  refine (coe_fixedPointsFiberEquiv_mk hx₀' hκ' hinj' hrange' (y := g * f y) ?_ ?_ h').symm
  · rw [hp', hy, map_smulₛₗ, hψ, mul_smul]
  · rw [hfκt, ht, ← hb, ← twistedConjugate_apply, ← twistedConjugate_apply,
      map_twistedConjugate f hf, twistedConjugate_mul_left]

end Values

end MulActionHom

namespace MonoidHom.TwistedConjClasses

variable {G A : Type*} [Group G] [Group A] {σ : G →* G} {τ : A →* A} {κ : A →* G} {g b : G}

section ConjPoint

/-- The type `G` with the action of `G` by conjugation. It is separate from `G`, on which `G`
acts by multiplication, and from `ConjAct G`, which is the acting group. -/
private def ConjPoint (G : Type*) : Type _ := G

/-- An element of `G` as a point of the conjugation action. -/
private def toPoint : G ≃ ConjPoint G := Equiv.refl G

/-- The action of `G` on `ConjPoint G` by conjugation. -/
private instance : MulAction G (ConjPoint G) :=
  MulAction.compHom G (MulAut.conj (G := G))

/-- An element acts on a point by conjugation. -/
private theorem smul_toPoint (x y : G) : x • toPoint y = toPoint (x * y * x⁻¹) := rfl

/-- A homomorphism is equivariant along itself for the actions by conjugation. -/
private def pointMap {G' : Type*} [Group G'] (f : G →* G') : ConjPoint G →ₑ[f] ConjPoint G' where
  toFun p := toPoint (f (toPoint.symm p))
  map_smul' x p := by
    obtain ⟨y, rfl⟩ := toPoint.surjective p
    simp only [smul_toPoint, Equiv.symm_apply_apply, map_mul, map_inv]

/-- The value of `pointMap f` at an element. -/
private theorem pointMap_toPoint {G' : Type*} [Group G'] (f : G →* G') (x : G) :
    pointMap f (toPoint x) = toPoint (f x) := rfl

/-- A point fixed by `σ` is fixed by `pointMap σ`. -/
private theorem pointMap_toPoint_of_map_eq (hg : σ g = g) : pointMap σ (toPoint g) = toPoint g := by
  rw [pointMap_toPoint, hg]

/-- The twisted centralizer of `b` consists of the points fixed by `x ↦ b * σ x * b⁻¹`. -/
private theorem mem_fixedSubgroup_iff_toPoint_mem (x : G) :
    x ∈ fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ) ↔
      toPoint x ∈ ((pointMap σ).innerTwist b).fixedPoints := by
  rw [mem_fixedSubgroup_conj_comp_iff, MulActionHom.mem_fixedPoints,
    MulActionHom.innerTwist_apply, pointMap_toPoint, smul_toPoint, toPoint.apply_eq_iff_eq]

/-- The conjugacy classes of the twisted centralizer of `b` are its orbits on the points fixed by
`x ↦ b * σ x * b⁻¹`. -/
private def conjClassesEquivOrbits (σ : G →* G) (g b : G) :
    {q : ConjClasses (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)) //
      ConjClasses.map (Subgroup.subtype _) q = ConjClasses.mk g} ≃
    {q : orbitRel.Quotient (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
        ((pointMap σ).innerTwist b).fixedPoints //
      SubMulAction.orbitRelQuotientMap _ q = Quotient.mk (orbitRel G (ConjPoint G)) (toPoint g)} :=
  -- The action on `ConjPoint` and the action of `ConjAct` are both `x * y * x⁻¹` by definition, so
  -- `ConjAct.mem_orbit_conjAct` describes the orbits of the subgroup and those of `G`.
  Equiv.subtypeEquiv
    (Quotient.congr (toPoint.subtypeEquiv mem_fixedSubgroup_iff_toPoint_mem) fun x y ↦
      ConjAct.mem_orbit_conjAct.symm.trans <| exists_congr fun _ ↦
        (toPoint.subtypeEquiv mem_fixedSubgroup_iff_toPoint_mem).injective.eq_iff.symm)
    fun q ↦ by
      induction q using Quotient.inductionOn with | h x =>
      -- `change` evaluates `ConjClasses.map` and `Quotient.congr` on the representative `x`. Both
      -- hold by definition. The representative is a `Quotient.mk` and not syntactically a
      -- `ConjClasses.mk`, so the evaluation lemmas do not match it.
      change ConjClasses.mk x.val = _ ↔ SubMulAction.orbitRelQuotientMap _ (Quotient.mk _
        ⟨toPoint x.val, (mem_fixedSubgroup_iff_toPoint_mem _).mp x.property⟩) = _
      rw [SubMulAction.orbitRelQuotientMap_mk, Quotient.eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact ConjAct.mem_orbit_conjAct.symm

/-- The value of `conjClassesEquivOrbits` on the class of `x` is the orbit of the point `x`. -/
private theorem conjClassesEquivOrbits_mk {x : fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)}
    (h : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x) = ConjClasses.mk g) :
    (conjClassesEquivOrbits σ g b ⟨ConjClasses.mk x, h⟩).val =
      Quotient.mk (orbitRel (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
        ((pointMap σ).innerTwist b).fixedPoints)
        ⟨toPoint x, (mem_fixedSubgroup_iff_toPoint_mem _).mp x.property⟩ :=
  rfl

/-- The orbit of the point `x` lies over the orbit of `g` when `x` is conjugate to `g` in `G`. -/
private theorem orbitRelQuotientMap_mk_toPoint
    {x : fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)}
    (h : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x) = ConjClasses.mk g) :
    SubMulAction.orbitRelQuotientMap _
        (Quotient.mk (orbitRel (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ))
        ((pointMap σ).innerTwist b).fixedPoints)
        ⟨toPoint x, (mem_fixedSubgroup_iff_toPoint_mem _).mp x.property⟩) =
      Quotient.mk (orbitRel G (ConjPoint G)) (toPoint g) :=
  conjClassesEquivOrbits_mk h ▸ (conjClassesEquivOrbits σ g b ⟨ConjClasses.mk x, h⟩).property

/-- For `g` fixed by `σ`, the conjugate `y * g * y⁻¹` lies in the twisted centralizer of `b`
exactly when `y⁻¹ * b * σ y` commutes with `g`. -/
theorem conj_mem_fixedSubgroup_conj_comp_iff (hg : σ g = g) (y : G) :
    y * g * y⁻¹ ∈ fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ) ↔
      y⁻¹ * b * σ y ∈ Subgroup.centralizer {g} := by
  rw [mem_fixedSubgroup_iff_toPoint_mem, ← smul_toPoint,
    MulActionHom.smul_mem_fixedPoints_innerTwist_iff (pointMap_toPoint_of_map_eq hg),
    ← stabilizer_comap_conj_eq_centralizer_singleton]
  rfl

/-- **Relative invariants of conjugate elements.** Let `σ` fix `g`, and let `κ` identify `A`,
with its endomorphism `τ`, with the centralizer of `g`. The conjugacy classes of the twisted
centralizer of `b` that lie in the conjugacy class of `g` in `G` correspond to the classes of
`H¹(τ, A)` over the class of `b` in `H¹(σ, G)`. The class of `y * g * y⁻¹` corresponds to the
class of `y⁻¹ * b * σ y`. -/
noncomputable def conjClassesFiberEquiv (hg : σ g = g) (hκ : κ.comp τ = σ.comp κ)
    (hinj : Function.Injective κ) (hrange : κ.range = Subgroup.centralizer {g}) (b : G) :
    {q : ConjClasses (fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)) //
      ConjClasses.map (Subgroup.subtype _) q = ConjClasses.mk g} ≃
    {c : τ.TwistedConjClasses // map κ hκ c = mk σ b} :=
  (conjClassesEquivOrbits σ g b).trans <|
    MulActionHom.fixedPointsFiberEquiv (φ := pointMap σ) (pointMap_toPoint_of_map_eq hg) hκ hinj
      (hrange.trans (stabilizer_comap_conj_eq_centralizer_singleton g).symm) b

variable (hg : σ g = g) (hκ : κ.comp τ = σ.comp κ) (hinj : Function.Injective κ)
  (hrange : κ.range = Subgroup.centralizer {g})
  {x : fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)}

/-- The bijection `conjClassesFiberEquiv` sends the class of `y * g * y⁻¹` to the class of
`y⁻¹ * b * σ y`, for every conjugator `y`. -/
theorem coe_conjClassesFiberEquiv_mk {y : G} (hx : (x : G) = y * g * y⁻¹) {t : A}
    (ht : κ t = y⁻¹ * b * σ y)
    (h : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x) = ConjClasses.mk g) :
    (conjClassesFiberEquiv hg hκ hinj hrange b ⟨ConjClasses.mk x, h⟩ : τ.TwistedConjClasses) =
      mk τ t := by
  rw [conjClassesFiberEquiv, Equiv.trans_apply,
    show conjClassesEquivOrbits σ g b ⟨ConjClasses.mk x, h⟩ =
        ⟨_, orbitRelQuotientMap_mk_toPoint h⟩ from Subtype.ext (conjClassesEquivOrbits_mk h)]
  exact MulActionHom.coe_fixedPointsFiberEquiv_mk (φ := pointMap σ)
    (pointMap_toPoint_of_map_eq hg) hκ hinj
    (hrange.trans (stabilizer_comap_conj_eq_centralizer_singleton g).symm)
    (p := ⟨toPoint x, (mem_fixedSubgroup_iff_toPoint_mem _).mp x.property⟩)
    ((congrArg toPoint hx).trans (smul_toPoint y g).symm) ht (orbitRelQuotientMap_mk_toPoint h)

end ConjPoint

variable (hg : σ g = g) (hκ : κ.comp τ = σ.comp κ) (hinj : Function.Injective κ)
  (hrange : κ.range = Subgroup.centralizer {g})
  {x : fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ)}

/-- The inverse of `conjClassesFiberEquiv` sends the class of `t` to the class of `y * g * y⁻¹`,
for every `y` with `κ t = y⁻¹ * b * σ y`. -/
theorem coe_conjClassesFiberEquiv_symm_mk {y : G} (hx : (x : G) = y * g * y⁻¹) {t : A}
    (ht : κ t = y⁻¹ * b * σ y) (h : map κ hκ (mk τ t) = mk σ b) :
    ((conjClassesFiberEquiv hg hκ hinj hrange b).symm ⟨mk τ t, h⟩).val = ConjClasses.mk x := by
  have hq : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x) = ConjClasses.mk g :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨y, hx.symm⟩).symm
  exact congrArg Subtype.val <| show (conjClassesFiberEquiv hg hκ hinj hrange b).symm _ =
    ⟨ConjClasses.mk x, hq⟩ from (Equiv.symm_apply_eq _).mpr <| Subtype.ext
      (coe_conjClassesFiberEquiv_mk hg hκ hinj hrange hx ht hq).symm

/-- **Naturality of `conjClassesFiberEquiv`**, together with the change of `b` in its class. Let
`f : G → G'` intertwine the endomorphisms, and let `f' : A → A'` be the map on the centralizers of
`g` and `f g`. If `b' = z * f b * (σ' z)⁻¹`, the invariant of `z * f x * z⁻¹` for `b'` is the
image under `f'` of the invariant of `x` for `b`. For `f = id` this is the transport from the
twisted centralizer of `b` to that of `z * b * (σ z)⁻¹` along conjugation by `z`. -/
theorem map_conjClassesFiberEquiv_mk {G' A' : Type*} [Group G'] [Group A'] {σ' : G' →* G'}
    {τ' : A' →* A'} {κ' : A' →* G'} {g' b' : G'} (hg' : σ' g' = g')
    (hκ' : κ'.comp τ' = σ'.comp κ') (hinj' : Function.Injective κ')
    (hrange' : κ'.range = Subgroup.centralizer {g'}) {f : G →* G'} (hf : f.comp σ = σ'.comp f)
    {f' : A →* A'} (hf' : f'.comp τ = τ'.comp f') (hfκ : κ'.comp f' = f.comp κ)
    (hfg : f g = g') {z : G'} (hb : z * f b * (σ' z)⁻¹ = b')
    {x' : fixedSubgroup ((MulAut.conj b').toMonoidHom.comp σ')}
    (hx' : (x' : G') = z * f x * z⁻¹)
    (h : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x) = ConjClasses.mk g)
    (h' : ConjClasses.map (Subgroup.subtype _) (ConjClasses.mk x') = ConjClasses.mk g') :
    map f' hf' (conjClassesFiberEquiv hg hκ hinj hrange b ⟨ConjClasses.mk x, h⟩).val =
      (conjClassesFiberEquiv hg' hκ' hinj' hrange' b' ⟨ConjClasses.mk x', h'⟩).val := by
  rw [conjClassesFiberEquiv, conjClassesFiberEquiv, Equiv.trans_apply, Equiv.trans_apply,
    show conjClassesEquivOrbits σ g b ⟨ConjClasses.mk x, h⟩ =
        ⟨_, orbitRelQuotientMap_mk_toPoint h⟩ from Subtype.ext (conjClassesEquivOrbits_mk h),
    show conjClassesEquivOrbits σ' g' b' ⟨ConjClasses.mk x', h'⟩ =
        ⟨_, orbitRelQuotientMap_mk_toPoint h'⟩ from Subtype.ext (conjClassesEquivOrbits_mk h')]
  exact MulActionHom.map_fixedPointsFiberEquiv_mk (φ := pointMap σ) (φ' := pointMap σ')
    (pointMap_toPoint_of_map_eq hg) hκ hinj
    (hrange.trans (stabilizer_comap_conj_eq_centralizer_singleton g).symm)
    (p := ⟨toPoint x, (mem_fixedSubgroup_iff_toPoint_mem _).mp x.property⟩)
    (pointMap_toPoint_of_map_eq hg') hκ' hinj'
    (hrange'.trans (stabilizer_comap_conj_eq_centralizer_singleton g').symm)
    hf hf' hfκ (pointMap f) ((pointMap_toPoint f g).trans (congrArg toPoint hfg)) hb
    (p' := ⟨toPoint x', (mem_fixedSubgroup_iff_toPoint_mem _).mp x'.property⟩)
    ((congrArg toPoint hx').trans (smul_toPoint z (f x)).symm)
    (orbitRelQuotientMap_mk_toPoint h) (orbitRelQuotientMap_mk_toPoint h')

end MonoidHom.TwistedConjClasses
